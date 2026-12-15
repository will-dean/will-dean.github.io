// Home page background: Will's painting, slowly rippling like water.
// A random water surface slides slowly over the painting, and wherever the surface tilts it pushes the
// painting sideways and up/down, the way light bends through water. The size, strength and speed of the
// ripples match the old Cargo ones; the surface itself is made fresh on every visit.
// Without WebGL the page just keeps the still painting from style.css.
// With "reduce motion" turned on, it draws one rippled frame and stops.
(() => {
  const canvas = document.createElement('canvas');
  canvas.id = 'ripple';
  const gl = canvas.getContext('webgl');
  if (!gl) return;
  const moving = !matchMedia('(prefers-reduced-motion: reduce)').matches;

  const vertexShader = `
    attribute vec2 corner;
    varying vec2 spot;
    void main() {
      spot = vec2(corner.x * 0.5 + 0.5, 0.5 - corner.y * 0.5);  // 0..1 across the screen, top left is 0,0
      gl_Position = vec4(corner, 0.0, 1.0);
    }`;

  const fragmentShader = `
    precision highp float;
    uniform sampler2D painting;
    uniform sampler2D bumps;  // repeats every 2560 screen pixels
    uniform vec2 screen;      // screen size in CSS pixels
    uniform vec2 picture;     // painting size in pixels
    uniform vec2 drift;       // how far the bumps have slid, in pixels
    varying vec2 spot;

    void main() {
      vec2 px = spot * screen;
      vec2 push = (texture2D(bumps, (px - drift) / 2560.0).rg - 0.5) * vec2(660.0, 480.0);
      float s = max(screen.x / picture.x, screen.y / picture.y);  // fit the painting to cover the screen
      vec2 uv = (px + push - (screen - picture * s) * 0.5) / (picture * s);
      vec3 colour = texture2D(painting, uv).rgb;
      gl_FragColor = vec4(mix(vec3(55.0 / 255.0), colour, 0.74), 1.0);  // under a light grey veil
    }`;

  // A 512 x 512 map of how a random water surface tilts, wrapping around at the edges.
  // Red is the left-right tilt (the sideways push), green the up-down tilt (the up/down push).
  // The surface is a few layers of random hills, from big swells down to small bumps.
  function makeBumps() {
    const N = 512, height = new Float32Array(N * N), map = new Uint8Array(N * N * 4).fill(255);
    const layers = [[256, .57], [128, 1], [64, .45], [32, .1], [16, .05], [8, .015]];  // [hill size in map pixels, height]
    const blend = t => t * t * t * (t * (t * 6 - 15) + 10);  // extra smooth, so the tilts have no creases
    for (const [size, strength] of layers) {
      const G = N / size, grid = Float32Array.from({ length: G * G }, Math.random);
      // for each pixel along a row (or column): its grid cell, the next cell, and how far across it is
      const cell = new Int32Array(N), next = new Int32Array(N), across = new Float32Array(N);
      for (let i = 0; i < N; i++) { cell[i] = Math.floor(i / size); next[i] = (cell[i] + 1) % G; across[i] = blend(i / size - cell[i]); }
      for (let y = 0; y < N; y++) {
        const r0 = cell[y] * G, r1 = next[y] * G, ty = across[y];
        for (let x = 0; x < N; x++) {
          const a = cell[x], b = next[x], tx = across[x];
          const top = grid[r0 + a] + (grid[r0 + b] - grid[r0 + a]) * tx;
          const bottom = grid[r1 + a] + (grid[r1 + b] - grid[r1 + a]) * tx;
          height[y * N + x] += strength * (top + (bottom - top) * ty);
        }
      }
    }
    const tilts = [new Float32Array(N * N), new Float32Array(N * N)];
    for (let y = 0; y < N; y++) {
      for (let x = 0; x < N; x++) {
        tilts[0][y * N + x] = height[y * N + (x + 1) % N] - height[y * N + (x + N - 1) % N];
        tilts[1][y * N + x] = height[(y + 1) % N * N + x] - height[(y + N - 1) % N * N + x];
      }
    }
    // scale the tilts so the pushes are as strong as the old Cargo ripple, centred on the middle value
    for (const [channel, spread] of [[0, .208], [1, .25]]) {
      const t = tilts[channel];
      let sum = 0, squares = 0;
      for (const v of t) { sum += v; squares += v * v; }
      const mean = sum / t.length, sd = Math.sqrt(squares / t.length - mean * mean);
      for (let i = 0; i < t.length; i++) map[i * 4 + channel] = Math.max(0, Math.min(255, Math.round(((t[i] - mean) / sd * spread + 0.5) * 255)));
    }
    return map;
  }

  function compile(type, source) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    return shader;
  }
  const program = gl.createProgram();
  gl.attachShader(program, compile(gl.VERTEX_SHADER, vertexShader));
  gl.attachShader(program, compile(gl.FRAGMENT_SHADER, fragmentShader));
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) return;
  gl.useProgram(program);

  // two triangles that cover the whole screen
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1]), gl.STATIC_DRAW);
  const corner = gl.getAttribLocation(program, 'corner');
  gl.enableVertexAttribArray(corner);
  gl.vertexAttribPointer(corner, 2, gl.FLOAT, false, 0, 0);
  const where = name => gl.getUniformLocation(program, name);

  function texture(unit, name, wrap) {
    gl.activeTexture(gl.TEXTURE0 + unit);
    gl.bindTexture(gl.TEXTURE_2D, gl.createTexture());
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, wrap);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, wrap);
    gl.uniform1i(where(name), unit);
  }

  function resize() {
    // full sharpness, but never more than about 2 million pixels, so phones and big screens stay smooth
    const scale = Math.min(devicePixelRatio, Math.sqrt(2e6 / (innerWidth * innerHeight)));
    canvas.width = Math.round(innerWidth * scale);
    canvas.height = Math.round(innerHeight * scale);
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.uniform2f(where('screen'), innerWidth, innerHeight);
  }

  function draw(ms) {
    const slid = 18 * ms / 1000;  // 18 pixels a second, down and a little left, like the Cargo setting
    gl.uniform2f(where('drift'), -0.31 * slid % 2560, 0.95 * slid % 2560);
    gl.drawArrays(gl.TRIANGLES, 0, 6);
    if (moving) requestAnimationFrame(draw);
  }

  const painting = new Image();
  painting.onload = () => {  // the bumps are made here, after the page has shown up, so they never hold it up
    texture(1, 'bumps', gl.REPEAT);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 512, 512, 0, gl.RGBA, gl.UNSIGNED_BYTE, makeBumps());
    texture(0, 'painting', gl.CLAMP_TO_EDGE);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGB, gl.RGB, gl.UNSIGNED_BYTE, painting);
    gl.uniform2f(where('picture'), painting.width, painting.height);
    document.body.prepend(canvas);
    resize();
    addEventListener('resize', resize);
    requestAnimationFrame(draw);
    canvas.className = 'ready';  // fades in over the still painting (see style.css)
  };
  painting.src = 'images/home-painting.webp';
})();
