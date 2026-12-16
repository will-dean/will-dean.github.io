/*
  AAA rational approximation, live.

  Left: a function f and its AAA approximant r. Under them, the complex plane with the poles
  of r, then the error |f - r|. All three share one x-axis.
  Right: r's barycentric weights, one bar per support point.
  Drag a bar to change a weight, or drag a support point (a dot) sideways.

      r(x) = sum_k w_k f_k / (x - t_k)  /  sum_k w_k / (x - t_k),    f_k = f(t_k)

  AAA: Nakatsukasa, Sete & Trefethen, "The AAA algorithm for rational approximation" (2018).
  Plain JS, no libraries.
*/
(function () {
  'use strict';

  var BURGUNDY = '#5c0a1c';
  var F_COLOUR = '#bcaeb1';                 // f is drawn wide and pale, r thin and dark on top of it
  var FAINT = 'rgba(92, 10, 28, .18)';      // axes, grid lines and the frames around the panels
  var HIGHLIGHT = 'rgba(92, 10, 28, .07)';  // behind the support point and bar under the pointer
  var POLE_RED = '#ff0000';                 // poles of r, in MATLAB's red, as in Trefethen's plots
  var NMAX = 20;                            // highest degree on the slider
  var SAMPLES = 1001;                       // AAA samples f at this many equally spaced points
  var PLOT_POINTS = 1500;                   // and the curves are drawn through this many

  // The gamma function: the Lanczos approximation (g = 7, 9 terms, about 15 digits) for x >= 1/2,
  // and the reflection formula Γ(x) Γ(1 − x) = π / sin(πx) below that.
  var LANCZOS = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313,
    -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  function gamma(x) {
    if (x < 0.5) {
      var k = Math.round(x), sinpi = (k % 2 ? -1 : 1) * Math.sin(Math.PI * (x - k));   // sin(πx), accurate near the poles
      return Math.PI / (sinpi * gamma(1 - x));
    }
    x -= 1;
    var sum = LANCZOS[0], t = x + 7.5;
    for (var i = 1; i < 9; i++) sum += LANCZOS[i] / (x + i);
    return Math.sqrt(2 * Math.PI) * Math.pow(t, x + 0.5) * Math.exp(-t) * sum;
  }

  // The functions to choose from, each on its own interval [a, b].
  // ylim and yticks: the top plot's window. im: how far up and down the complex plane reaches.
  // poles: the poles of f itself in that window, as [re, im], to compare with r's.
  // (Γ's interval is chosen so that no sample lands right on one of its poles.)
  var FUNCTIONS = [
    { name: 'tanh(x)', f: Math.tanh, a: -5, b: 5, ylim: [-1.5, 1.5], yticks: [-1, 1], im: 6, n: 5,
      poles: [[0, Math.PI / 2], [0, -Math.PI / 2], [0, 3 * Math.PI / 2], [0, -3 * Math.PI / 2]] },
    { name: '|x|', f: Math.abs, a: -1, b: 1, ylim: [-0.35, 1.35], yticks: [0, 1], im: 0.5, n: 8, poles: [] },
    { name: 'tan(x)', f: Math.tan, a: -4, b: 4, ylim: [-6, 6], yticks: [-5, 5], im: 2, n: 7,
      poles: [[-Math.PI / 2, 0], [Math.PI / 2, 0]] },
    { name: '1/(1+25x²)', f: function (x) { return 1 / (1 + 25 * x * x); }, a: -1, b: 1, ylim: [-0.35, 1.35], yticks: [0, 1], im: 0.5, n: 2,
      poles: [[0, 0.2], [0, -0.2]] },
    { name: 'Γ(x)', f: gamma, a: -3.7, b: 4.1, ylim: [-8, 8], yticks: [-5, 5], im: 1, n: 10,
      poles: [[-3, 0], [-2, 0], [-1, 0], [0, 0]] },
    { name: 'exp(x)', f: Math.exp, a: -1, b: 1, ylim: [-0.4, 3.1], yticks: [0, 1, 2], im: 2, n: 4, poles: [] }
  ];

  /* ---------- the algorithm ---------- */

  // Smallest right singular vector of a matrix given as an array of columns.
  // One-sided Jacobi: rotate pairs of columns until all of them are orthogonal,
  // keeping track of the rotations in V. Short, and accurate for small singular values.
  function smallestSingularVector(cols) {
    var c = cols.length, m = cols[0].length, V = [], i, p, q, k;
    for (i = 0; i < c; i++) { V.push(new Float64Array(c)); V[i][i] = 1; }
    for (var sweep = 0; sweep < 60; sweep++) {
      var rotated = false;
      for (p = 0; p < c - 1; p++) {
        for (q = p + 1; q < c; q++) {
          var a = cols[p], b = cols[q], alpha = 0, beta = 0, gamma = 0;
          for (i = 0; i < m; i++) { alpha += a[i] * a[i]; beta += b[i] * b[i]; gamma += a[i] * b[i]; }
          if (Math.abs(gamma) <= 1e-15 * Math.sqrt(alpha * beta)) continue;
          rotated = true;
          var zeta = (beta - alpha) / (2 * gamma);
          var t = (zeta >= 0 ? 1 : -1) / (Math.abs(zeta) + Math.sqrt(1 + zeta * zeta));
          var cs = 1 / Math.sqrt(1 + t * t), sn = cs * t, x, y;
          for (i = 0; i < m; i++) { x = a[i]; y = b[i]; a[i] = cs * x - sn * y; b[i] = sn * x + cs * y; }
          var vp = V[p], vq = V[q];
          for (i = 0; i < c; i++) { x = vp[i]; y = vq[i]; vp[i] = cs * x - sn * y; vq[i] = sn * x + cs * y; }
        }
      }
      if (!rotated) break;
    }
    var best = 0, smallest = Infinity;
    for (k = 0; k < c; k++) {
      var s = 0;
      for (i = 0; i < m; i++) s += cols[k][i] * cols[k][i];
      if (s < smallest) { smallest = s; best = k; }
    }
    return Array.from(V[best]);
  }

  // Least-squares weights for given support points t (with f values f there), from samples Z, F:
  // the smallest singular vector of the Loewner matrix (F_i - f_k) / (Z_i - t_k).
  // This is the second half of every AAA step, and it's also used when you move a support point.
  function weightsFor(Z, F, t, f) {
    var rows = [];
    for (var i = 0; i < Z.length; i++) if (t.indexOf(Z[i]) < 0) rows.push(i);
    var cols = t.map(function (tk, k) {
      return Float64Array.from(rows, function (i) { return (F[i] - f[k]) / (Z[i] - tk); });
    });
    return smallestSingularVector(cols);
  }

  // r(x) in barycentric form. At a support point it's f there. A weight of 0 drops its point out.
  function evalR(x, t, f, w) {
    var N = 0, D = 0;
    for (var k = 0; k < t.length; k++) {
      if (w[k] === 0) continue;
      if (x === t[k]) return f[k];
      var c = w[k] / (x - t[k]);
      N += c * f[k];
      D += c;
    }
    return N / D;
  }

  // AAA on samples Z, F. Returns every step: steps[n] has n+1 support points t, values f, weights w.
  // Stops early once r matches F to 13 digits.
  function aaa(Z, F, nmax) {
    var m = Z.length, R = new Float64Array(m), isSupport = new Uint8Array(m);
    var t = [], f = [], steps = [], scale = 0, i;
    for (i = 0; i < m; i++) scale = Math.max(scale, Math.abs(F[i]));
    for (var n = 0; n <= nmax; n++) {
      // the next support point goes where the error is worst
      var j = 0, worst = -1;
      for (i = 0; i < m; i++) {
        if (!isSupport[i] && Math.abs(F[i] - R[i]) > worst) { worst = Math.abs(F[i] - R[i]); j = i; }
      }
      if (n > 0 && worst <= 1e-13 * scale) break;
      isSupport[j] = 1;
      t.push(Z[j]);
      f.push(F[j]);
      var w = weightsFor(Z, F, t, f);
      for (i = 0; i < m; i++) R[i] = isSupport[i] ? F[i] : evalR(Z[i], t, f, w);
      steps.push({ t: t.slice(), f: f.slice(), w: w });
    }
    return steps;
  }

  // All the poles of r, real and complex, as [re, im] pairs. They're the roots of the polynomial
  //   q(z) = sum_k w_k prod_{j != k} (z - t_j)     (r's denominator times prod_j (z - t_j)),
  // found all at once by the Aberth–Ehrlich iteration. That only needs q'/q, which comes
  // straight from the barycentric form: q'/q = sum_j 1/(z - t_j) + D'(z)/D(z), D(z) = sum_k w_k/(z - t_k).
  function polesOf(t, w, a, b) {
    var T = [], W = [], i, j, k;
    for (k = 0; k < t.length; k++) if (w[k] !== 0) { T.push(t[k]); W.push(w[k]); }
    var m = T.length - 1;   // q has degree m
    if (m < 1) return [];
    // start from points spread around a circle a bit bigger than the interval
    var zr = [], zi = [];
    for (i = 0; i < m; i++) {
      var angle = 2 * Math.PI * (i + 0.25) / m + 0.4;
      zr.push((a + b) / 2 + (b - a) * Math.cos(angle));
      zi.push((b - a) * Math.sin(angle));
    }
    for (var iter = 0; iter < 300; iter++) {
      var moved = 0;
      for (i = 0; i < m; i++) {
        var x = zr[i], y = zi[i], Sr = 0, Si = 0, Dr = 0, Di = 0, Pr = 0, Pi = 0;
        for (k = 0; k < T.length; k++) {
          var dx = x - T[k], den = dx * dx + y * y, ur = dx / den, ui = -y / den;  // 1/(z - t_k)
          Sr += ur; Si += ui;
          Dr += W[k] * ur; Di += W[k] * ui;                                        // D(z)
          Pr -= W[k] * (ur * ur - ui * ui); Pi -= W[k] * 2 * ur * ui;              // D'(z)
        }
        var dd = Dr * Dr + Di * Di;
        if (!(dd > 0) || !isFinite(dd)) continue;
        var Lr = Sr + (Pr * Dr + Pi * Di) / dd, Li = Si + (Pi * Dr - Pr * Di) / dd;  // q'/q
        for (j = 0; j < m; j++) {
          if (j === i) continue;
          var ex = x - zr[j], ey = y - zi[j], e2 = ex * ex + ey * ey;
          Lr -= ex / e2; Li += ey / e2;   // minus sum over the other roots of 1/(z_i - z_j)
        }
        var l2 = Lr * Lr + Li * Li, sr = Lr / l2, si = -Li / l2;  // the Aberth step is 1 over that
        if (!isFinite(sr) || !isFinite(si)) continue;
        zr[i] = x - sr; zi[i] = y - si;
        moved = Math.max(moved, Math.hypot(sr, si) / (1 + Math.hypot(x, y)));
      }
      if (moved < 1e-13) break;
    }
    // a root that ran off to infinity is a degree that dropped, not a pole
    var poles = [];
    for (i = 0; i < m; i++) if (Math.hypot(zr[i], zi[i]) < 1e8 * (b - a)) poles.push([zr[i], zi[i]]);
    return poles;
  }

  /* ---------- page state ---------- */

  var fn, steps, n;          // chosen function, its AAA steps, chosen degree
  var aaaT, aaaF, aaaW;      // AAA's support points, f there, and weights, for this degree
  var aaaErr;                // AAA's largest error |f - r| on the plot grid
  var t, fk, w;              // the support points, f there, and weights you're playing with
  var order;                 // support point indices, left to right (the bars' order)
  var X, FX;                 // the plot grid and f on it
  var hover = -1, drag = null, barMax = 1, pending = false, needRefit = false;

  var plotCanvas = document.getElementById('aaa-plot');
  var poleCanvas = document.getElementById('aaa-poles');
  var errCanvas = document.getElementById('aaa-err');
  var barCanvas = document.getElementById('aaa-bars');
  var slider = document.getElementById('aaa-n');
  var nLabel = document.getElementById('aaa-n-label');
  var readout = document.getElementById('aaa-readout');
  var barInfo = document.getElementById('aaa-bar-info');
  var resetButton = document.getElementById('aaa-reset');

  function linspace(a, b, m) {
    var z = new Float64Array(m);
    for (var i = 0; i < m; i++) z[i] = a + (b - a) * i / (m - 1);
    return z;
  }

  function chooseFunction(i) {
    fn = FUNCTIONS[i];
    if (!fn.steps) {
      fn.Z = linspace(fn.a, fn.b, SAMPLES);
      fn.F = fn.Z.map(fn.f);
      fn.steps = aaa(fn.Z, fn.F, NMAX);
    }
    steps = fn.steps;
    X = linspace(fn.a, fn.b, PLOT_POINTS);
    FX = X.map(fn.f);
    slider.max = steps.length - 1;
    document.querySelectorAll('.aaa-fns button').forEach(function (b, j) {
      b.setAttribute('aria-pressed', i === j);
    });
    chooseDegree(Math.min(fn.n, steps.length - 1));
  }

  function chooseDegree(k) {
    n = k;
    slider.value = n;
    var stopped = n === steps.length - 1 && n < NMAX ? ' (AAA is done: r matches f to 13 digits)' : '';
    nLabel.textContent = 'degree n = ' + n + stopped;
    aaaT = steps[n].t; aaaF = steps[n].f; aaaW = steps[n].w;
    aaaErr = 0;
    for (var i = 0; i < X.length; i++) aaaErr = Math.max(aaaErr, Math.abs(FX[i] - evalR(X[i], aaaT, aaaF, aaaW)));
    reset();
  }

  // back to AAA's own support points and weights
  function reset() {
    t = aaaT.slice(); fk = aaaF.slice(); w = aaaW.slice();
    barMax = 1.3 * Math.max.apply(null, aaaW.map(Math.abs));
    hover = -1;
    requestDraw();
  }

  function changed() {
    return t.some(function (x, k) { return x !== aaaT[k]; }) || w.some(function (x, k) { return x !== aaaW[k]; });
  }

  // After a support point moves: least-squares weights for the new points, AAA's rule.
  function refit() {
    var v = weightsFor(fn.Z, fn.F, t, fk), dot = 0;
    for (var k = 0; k < v.length; k++) dot += v[k] * w[k];
    w = dot < 0 ? v.map(function (x) { return -x; }) : v;   // keep the bars from all flipping sign
    var big = Math.max.apply(null, w.map(Math.abs));
    if (big > barMax) barMax = 1.3 * big;
  }

  // Redraw at most once per frame, however fast the pointer moves.
  function requestDraw() {
    if (pending) return;
    pending = true;
    requestAnimationFrame(function () {
      pending = false;
      if (needRefit) { refit(); needRefit = false; }
      draw();
    });
  }

  /* ---------- drawing ---------- */

  function rem() { return parseFloat(getComputedStyle(document.documentElement).fontSize); }

  // Size a canvas to its box on the page (sharp on retina screens) and return its 2D context.
  function prepare(canvas) {
    var dpr = window.devicePixelRatio || 1, W = canvas.clientWidth, H = canvas.clientHeight;
    if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(H * dpr)) {
      canvas.width = Math.round(W * dpr);
      canvas.height = Math.round(H * dpr);
    }
    var ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, W, H);
    ctx.font = '400 ' + (1.1 * rem()) + 'px system-ui, -apple-system, "Segoe UI", Roboto, Arial, sans-serif';
    ctx.lineJoin = 'round'; ctx.lineCap = 'round';
    return { ctx: ctx, W: W, H: H };
  }

  // The three left panels share one x-axis: the interval [a, b].
  function xAxis(W) {
    var r = rem(), left = 4.4 * r, right = W - 1 * r;   // room on the left for labels like −0.5i
    return {
      left: left,
      right: right,
      px: function (x) { return left + (x - fn.a) / (fn.b - fn.a) * (right - left); },
      x: function (px) { return fn.a + (px - left) / (right - left) * (fn.b - fn.a); }
    };
  }

  // Where things go on the top plot (under its legend).
  function plotGeometry(W, H) {
    var r = rem(), g = xAxis(W);
    g.top = 3 * r;
    g.bottom = H - 0.6 * r;
    g.py = function (y) { return g.bottom - (y - fn.ylim[0]) / (fn.ylim[1] - fn.ylim[0]) * (g.bottom - g.top); };
    return g;
  }

  function line(ctx, x0, y0, x1, y1) { ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke(); }

  // Every panel has a light frame, and a line along its top with its title and legend.
  function frame(ctx, W, H) {
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    ctx.strokeRect(0.5, 0.5, W - 1, H - 1);
  }

  // items: [mark, label] pairs, where mark draws a small sample of something on the plot
  // (one of the functions below), or is null for a plain title.
  function header(ctx, items) {
    var r = rem(), x = 1.1 * r, y = 1 * r;
    items.forEach(function (item) {
      if (item[0]) { item[0](ctx, x + 0.8 * r, y + 0.6 * r); x += 2 * r; }
      ctx.fillStyle = BURGUNDY; ctx.textAlign = 'left'; ctx.textBaseline = 'top';
      ctx.fillText(item[1], x, y);
      x += ctx.measureText(item[1]).width + 1.6 * r;
    });
  }

  // The marks on the plots, each centred at (x, y); the legends use the same ones.
  function fSample(ctx, x, y) {
    var r = rem();
    ctx.strokeStyle = F_COLOUR; ctx.lineWidth = 0.7 * r;
    line(ctx, x - 0.45 * r, y, x + 0.45 * r, y);
  }
  function rSample(ctx, x, y) {
    var r = rem();
    ctx.strokeStyle = BURGUNDY; ctx.lineWidth = 0.17 * r;
    line(ctx, x - 0.7 * r, y, x + 0.7 * r, y);
  }
  function dot(ctx, x, y, big) {   // a support point
    ctx.fillStyle = BURGUNDY;
    ctx.beginPath(); ctx.arc(x, y, (big ? 0.6 : 0.42) * rem(), 0, 2 * Math.PI); ctx.fill();
  }
  function poleDot(ctx, x, y) {    // a pole of r: a filled red dot
    ctx.fillStyle = POLE_RED;
    ctx.beginPath(); ctx.arc(x, y, 0.4 * rem(), 0, 2 * Math.PI); ctx.fill();
  }
  function ring(ctx, x, y) {       // a pole of f
    var r = rem();
    ctx.strokeStyle = F_COLOUR; ctx.lineWidth = 0.22 * r;
    ctx.beginPath(); ctx.arc(x, y, 0.6 * r, 0, 2 * Math.PI); ctx.stroke();
  }

  // A soft vertical band behind the support point under the pointer, in each left panel.
  function hoverBand(ctx, g, top, bottom) {
    if (hover < 0) return;
    ctx.strokeStyle = HIGHLIGHT; ctx.lineWidth = 1.6 * rem(); ctx.lineCap = 'butt';
    line(ctx, g.px(t[hover]), top, g.px(t[hover]), bottom);
    ctx.lineCap = 'round';
  }

  // Draw y = Y[i] through the plot grid. The line breaks where it jumps off the top
  // of the plot and comes back from the bottom (a pole), instead of drawing a vertical streak.
  function curve(ctx, Y, px, py, H) {
    ctx.beginPath();
    var penDown = false, prev = 0;
    for (var i = 0; i < X.length; i++) {
      var y = py(Y[i]);
      if (!isFinite(y)) { penDown = false; continue; }
      y = Math.max(-H, Math.min(2 * H, y));
      if (penDown && ((prev < 0 && y > H) || (prev > H && y < 0))) penDown = false;
      if (penDown) ctx.lineTo(px(X[i]), y); else ctx.moveTo(px(X[i]), y);
      penDown = true;
      prev = y;
    }
    ctx.stroke();
  }

  // Real poles of r in the interval: the zeros of D(x) = sum w_k / (x - t_k).
  // Next to a support point D is huge, with the sign of that point's weight (flipped on its left side).
  // So between two neighbouring support points whose weights have the same sign, D must cross zero.
  // We look for sign changes inside each gap between support points (sampled more densely near
  // the ends of the gap), then pin each zero down by bisection.
  function realPoles() {
    var nodes = order.filter(function (k) { return w[k] !== 0; });
    function D(x) { var s = 0; for (var j = 0; j < nodes.length; j++) s += w[nodes[j]] / (x - t[nodes[j]]); return s; }
    var poles = [], K = 120;
    for (var g = 0; g <= nodes.length; g++) {
      var lo = g > 0 ? t[nodes[g - 1]] : fn.a, hi = g < nodes.length ? t[nodes[g]] : fn.b;
      if (hi <= lo) continue;
      // (x, sign of D) pairs across the gap; at a support point, the sign just inside the gap
      var xs = [lo], signs = [g > 0 ? Math.sign(w[nodes[g - 1]]) : Math.sign(D(lo))];
      for (var i = 1; i <= K; i++) {
        var x = lo + (hi - lo) * (1 - Math.cos(Math.PI * i / (K + 1))) / 2;
        xs.push(x); signs.push(Math.sign(D(x)));
      }
      xs.push(hi); signs.push(g < nodes.length ? -Math.sign(w[nodes[g]]) : Math.sign(D(hi)));
      for (i = 1; i < xs.length; i++) {
        if (signs[i - 1] * signs[i] >= 0) continue;
        var a = xs[i - 1], b = xs[i], sa = signs[i - 1];
        for (var it = 0; it < 60; it++) {
          var mid = (a + b) / 2;
          if (Math.sign(D(mid)) === sa) a = mid; else b = mid;
        }
        poles.push((a + b) / 2);
      }
    }
    return poles;
  }

  function draw() {
    order = t.map(function (_, k) { return k; }).sort(function (a, b) { return t[a] - t[b]; });
    var RX = X.map(function (x) { return evalR(x, t, fk, w); });
    var real = realPoles();
    drawPlot(RX, real);
    drawPoles(polesOf(t, w, fn.a, fn.b));
    var err = drawError(RX);
    drawBars();
    showReadout(err, real);
  }

  function drawPlot(RX, realP) {
    var c = prepare(plotCanvas), ctx = c.ctx, W = c.W, H = c.H, r = rem(), g = plotGeometry(W, H);
    var px = g.px, py = g.py;

    frame(ctx, W, H);
    header(ctx, [[fSample, 'f'], [rSample, 'r'], [dot, 'support points (drag them sideways)']]);

    // axes, and a few y values in the margin
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    line(ctx, g.left, py(0), g.right, py(0));
    line(ctx, px(0), g.top, px(0), g.bottom);
    ctx.fillStyle = BURGUNDY; ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
    fn.yticks.forEach(function (y) {
      ctx.fillText(fmt(y), g.left - 0.8 * r, py(y));
      line(ctx, g.left - 0.4 * r, py(y), g.left, py(y));
    });

    // inside the frame and under the legend (where r shoots off past the top, it stops here)
    ctx.save();
    ctx.beginPath(); ctx.rect(g.left - r, g.top - 0.4 * r, W - 1 - (g.left - r), H - 1 - (g.top - 0.4 * r)); ctx.clip();
    hoverBand(ctx, g, g.top, g.bottom);

    // real poles of r: dashed lines, down to the red dot on the real axis in the panel below
    ctx.strokeStyle = POLE_RED; ctx.lineWidth = 1; ctx.setLineDash([4, 4]);
    realP.forEach(function (p) { line(ctx, px(p), g.top, px(p), H); });
    ctx.setLineDash([]);

    ctx.strokeStyle = F_COLOUR; ctx.lineWidth = 0.7 * r; curve(ctx, FX, px, py, H);
    ctx.strokeStyle = BURGUNDY; ctx.lineWidth = 0.17 * r; curve(ctx, RX, px, py, H);

    // support points; where you've moved one, a faint ring shows where AAA had it
    for (var k = 0; k < t.length; k++) {
      if (t[k] !== aaaT[k]) {
        ctx.strokeStyle = BURGUNDY; ctx.lineWidth = 1; ctx.globalAlpha = 0.45;
        ctx.beginPath(); ctx.arc(px(aaaT[k]), py(aaaF[k]), 0.4 * r, 0, 2 * Math.PI); ctx.stroke();
        ctx.globalAlpha = 1;
      }
      dot(ctx, px(t[k]), py(fk[k]), k === hover);
    }
    ctx.restore();
  }

  // The complex plane: the interval [a, b] runs along the middle (the real axis), lined up with
  // the plot above. Red dots are the poles of r, gray rings the poles of f.
  function drawPoles(poles) {
    var c = prepare(poleCanvas), ctx = c.ctx, W = c.W, H = c.H, r = rem(), g = xAxis(W);
    var top = 3 * r, bottom = H - 0.6 * r, mid = (top + bottom) / 2;
    var py = function (im) { return mid - im / fn.im * (mid - top); };
    var inside = function (p) { return p[0] >= fn.a && p[0] <= fn.b && Math.abs(p[1]) <= fn.im; };

    frame(ctx, W, H);
    header(ctx, [[null, 'poles in the complex plane'], [poleDot, 'poles of r'], [ring, 'poles of f']]);

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    line(ctx, g.left, mid, g.right, mid);
    line(ctx, g.px(0), top, g.px(0), bottom);
    ctx.fillStyle = BURGUNDY; ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
    ctx.fillText(fmt(fn.im) + 'i', g.left - 0.8 * r, top + 0.3 * r);
    ctx.fillText(fmt(-fn.im) + 'i', g.left - 0.8 * r, bottom - 0.3 * r);

    ctx.save();
    ctx.beginPath(); ctx.rect(g.left - r, top - 0.8 * r, W - 1 - (g.left - r), H - 1 - (top - 0.8 * r)); ctx.clip();
    hoverBand(ctx, g, top, bottom);

    for (var k = 0; k < t.length; k++) {
      ctx.fillStyle = BURGUNDY;
      ctx.beginPath(); ctx.arc(g.px(t[k]), mid, (k === hover ? 0.4 : 0.25) * r, 0, 2 * Math.PI); ctx.fill();
    }

    fn.poles.filter(inside).forEach(function (p) { ring(ctx, g.px(p[0]), py(p[1])); });

    var outside = 0;
    poles.forEach(function (p) {
      if (inside(p)) poleDot(ctx, g.px(p[0]), py(p[1])); else outside++;
    });
    ctx.restore();

    if (outside) {
      ctx.fillStyle = BURGUNDY; ctx.textAlign = 'right'; ctx.textBaseline = 'top';
      ctx.fillText('+ ' + outside + ' out of view', g.right, top);
    }
  }

  // |f - r| on a log scale from 1e-16 to 1e2, with the x-axis labelled underneath.
  // Returns the largest error.
  function drawError(RX) {
    var c = prepare(errCanvas), ctx = c.ctx, W = c.W, H = c.H, r = rem(), g = xAxis(W);
    var top = 3 * r, bottom = H - 2.2 * r, lo = -16, hi = 2;
    var py = function (e) { return bottom - (e - lo) / (hi - lo) * (bottom - top); };

    frame(ctx, W, H);
    header(ctx, [[null, 'error |f − r|']]);

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1; ctx.fillStyle = BURGUNDY;
    ctx.textAlign = 'right'; ctx.textBaseline = 'middle';
    [0, -8, -16].forEach(function (e) {
      line(ctx, g.left, py(e), g.right, py(e));
      ctx.fillText(e === 0 ? '1' : '10' + sup(e), g.left - 0.8 * r, py(e));
    });
    ctx.textBaseline = 'top';
    ctx.textAlign = 'left'; ctx.fillText(fmt(fn.a), g.left, bottom + 0.8 * r);
    ctx.textAlign = 'center'; ctx.fillText('0', g.px(0), bottom + 0.8 * r);
    ctx.textAlign = 'right'; ctx.fillText(fmt(fn.b), g.right, bottom + 0.8 * r);

    var E = [], biggest = 0;
    for (var i = 0; i < X.length; i++) {
      var e = Math.abs(FX[i] - RX[i]);
      if (!isFinite(e)) e = Infinity;
      biggest = Math.max(biggest, e);
      E.push(Math.max(lo, Math.min(hi, Math.log10(e))));
    }
    ctx.save();
    ctx.beginPath(); ctx.rect(g.left, 0, g.right - g.left, H); ctx.clip();
    hoverBand(ctx, g, top, bottom);
    ctx.strokeStyle = BURGUNDY; ctx.lineWidth = 0.12 * r;
    ctx.beginPath();
    for (i = 0; i < X.length; i++) {
      if (i === 0) ctx.moveTo(g.px(X[i]), py(E[i])); else ctx.lineTo(g.px(X[i]), py(E[i]));
    }
    ctx.stroke();
    ctx.restore();
    return biggest;
  }

  // The weights panel: a light frame, a title, and one column per support point, left to right.
  // Bars go up for positive weights.
  function barLayout() {
    var W = barCanvas.clientWidth, H = barCanvas.clientHeight, r = rem();
    var pad = 0.6 * r, top = 3.2 * r, bottom = H - 2.8 * r;
    return {
      pad: pad,
      col: (W - 2 * pad) / t.length,
      mid: (top + bottom) / 2,
      unit: (bottom - top) / 2 / barMax,   // pixels per unit of weight
      bottom: bottom
    };
  }

  function drawBars() {
    var c = prepare(barCanvas), ctx = c.ctx, W = c.W, H = c.H, r = rem(), L = barLayout();

    frame(ctx, W, H);
    header(ctx, [[null, 'barycentric weights']]);
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    line(ctx, L.pad, L.mid, W - L.pad, L.mid);

    var showLabels = L.col > 3.8 * r;
    for (var j = 0; j < order.length; j++) {
      var k = order[j], x0 = L.pad + j * L.col, bw = Math.max(2, Math.min(0.6 * L.col, 5 * r));
      var cx = x0 + L.col / 2, y = L.mid - w[k] * L.unit;

      if (k === hover) { ctx.fillStyle = HIGHLIGHT; ctx.fillRect(x0 + 1, 2.6 * r, L.col - 2, H - 3.2 * r); }

      ctx.fillStyle = BURGUNDY;
      ctx.fillRect(cx - bw / 2, Math.min(y, L.mid), bw, Math.abs(y - L.mid));

      // AAA's own weight, as a dashed outline, once this bar has moved away from it
      // (not for a support point you've moved: AAA's weight belonged to a different point)
      if (w[k] !== aaaW[k] && t[k] === aaaT[k]) {
        var ya = L.mid - aaaW[k] * L.unit;
        ctx.strokeStyle = BURGUNDY; ctx.lineWidth = 1; ctx.setLineDash([3, 3]);
        ctx.strokeRect(cx - bw / 2, Math.min(ya, L.mid), bw, Math.abs(ya - L.mid));
        ctx.setLineDash([]);
      }

      if (showLabels) {
        ctx.fillStyle = BURGUNDY; ctx.textAlign = 'center'; ctx.textBaseline = 'top';
        ctx.fillText(fmt(t[k]), cx, L.bottom + 0.9 * r);
      }

      // neighbours with the same sign: r must have a pole between their support points
      if (j > 0 && w[k] * w[order[j - 1]] > 0) poleDot(ctx, x0, L.mid);
    }

    if (hover >= 0) {
      var moved = t[hover] !== aaaT[hover];
      barInfo.textContent = 'support point t = ' + fmt(t[hover]) + (moved ? ' (AAA had it at ' + fmt(aaaT[hover]) + ')' : '') +
        ', weight = ' + minus(w[hover].toFixed(3)) +
        (!moved && w[hover] !== aaaW[hover] ? ' (AAA: ' + minus(aaaW[hover].toFixed(3)) + ')' : '');
    } else {
      barInfo.textContent = 'drag a bar up or down';
    }
  }

  function showReadout(err, realP) {
    var text = 'max |f − r| = ' + sci(err);
    if (changed()) text += ' (AAA’s r: ' + sci(aaaErr) + ')';
    if (realP.length) text += ' · r has ' + (realP.length === 1 ? 'a pole' : realP.length + ' poles') + ' in the interval';
    readout.textContent = text;
    resetButton.hidden = !changed();
  }

  /* ---------- numbers as text ---------- */

  var SUPERSCRIPT = { '-': '⁻', '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹' };
  function sup(e) { return String(e).split('').map(function (ch) { return SUPERSCRIPT[ch]; }).join(''); }
  function sci(x) {
    if (!isFinite(x)) return '∞';
    if (x === 0) return '0';
    var e = Math.floor(Math.log10(x)), m = x / Math.pow(10, e);
    if (m >= 9.95) { m = 1; e++; }
    return e >= -2 && e <= 2 ? String(+x.toPrecision(2)) : m.toFixed(1) + ' × 10' + sup(e);
  }
  function minus(s) { return s.replace('-', '−'); }
  function fmt(x) { return minus(Math.abs(x) >= 0.1 || x === 0 ? String(+x.toFixed(2)) : String(+x.toPrecision(2))); }

  /* ---------- dragging ---------- */

  // the bar under the pointer
  function barAt(e) {
    var box = barCanvas.getBoundingClientRect(), L = barLayout();
    var j = Math.floor((e.clientX - box.left - L.pad) / L.col);
    return j >= 0 && j < order.length ? order[j] : -1;
  }

  // the support point whose dot is nearest the pointer, if it's close enough to grab
  function dotAt(e) {
    var box = plotCanvas.getBoundingClientRect(), g = plotGeometry(box.width, box.height);
    var reach = (e.pointerType === 'mouse' ? 1.2 : 2.4) * rem(), best = -1;
    for (var k = 0; k < t.length; k++) {
      var d = Math.hypot(g.px(t[k]) - (e.clientX - box.left), g.py(fk[k]) - (e.clientY - box.top));
      if (d < reach) { reach = d; best = k; }
    }
    return best;
  }

  function setHover(k) { if (k !== hover) { hover = k; requestDraw(); } }
  function endDrag() { drag = null; }

  barCanvas.addEventListener('pointerdown', function (e) {
    var k = barAt(e);
    if (k < 0) return;
    barCanvas.setPointerCapture(e.pointerId);
    drag = { k: k, y: e.clientY, w: w[k] };
    hover = k;
    requestDraw();
  });
  barCanvas.addEventListener('pointermove', function (e) {
    if (drag) {
      // move the bar by however far the pointer moved (so a tap doesn't make it jump)
      var v = drag.w - (e.clientY - drag.y) / barLayout().unit;
      w[drag.k] = Math.max(-barMax, Math.min(barMax, v));
      requestDraw();
    } else if (e.pointerType === 'mouse') {
      setHover(barAt(e));
    }
  });

  plotCanvas.addEventListener('pointerdown', function (e) {
    var k = dotAt(e);
    if (k < 0) return;
    plotCanvas.setPointerCapture(e.pointerId);
    drag = { k: k };
    hover = k;
    requestDraw();
  });
  plotCanvas.addEventListener('pointermove', function (e) {
    if (drag) {
      // slide the support point along f; the weights re-fit by least squares
      var box = plotCanvas.getBoundingClientRect(), g = xAxis(box.width);
      var x = Math.max(fn.a, Math.min(fn.b, g.x(e.clientX - box.left)));
      var taken = t.some(function (tj, j) { return j !== drag.k && Math.abs(tj - x) < 1e-9 * (fn.b - fn.a); });
      if (taken || x === t[drag.k]) return;
      t[drag.k] = x;
      fk[drag.k] = fn.f(x);
      needRefit = true;
      requestDraw();
    } else if (e.pointerType === 'mouse') {
      var k = dotAt(e);
      plotCanvas.style.cursor = k >= 0 ? 'ew-resize' : '';
      setHover(k);
    }
  });

  [barCanvas, plotCanvas].forEach(function (canvas) {
    canvas.addEventListener('pointerup', endDrag);
    canvas.addEventListener('pointercancel', endDrag);
    canvas.addEventListener('pointerleave', function (e) {
      if (!drag && e.pointerType === 'mouse') setHover(-1);
    });
  });

  /* ---------- controls ---------- */

  var fnButtons = document.querySelector('.aaa-fns');
  FUNCTIONS.forEach(function (g, i) {
    var b = document.createElement('button');
    b.type = 'button';
    b.textContent = g.name;
    b.onclick = function () { chooseFunction(i); };
    fnButtons.appendChild(b);
  });
  slider.oninput = function () { chooseDegree(+slider.value); };
  resetButton.onclick = reset;
  window.addEventListener('resize', requestDraw);

  chooseFunction(0);
})();
