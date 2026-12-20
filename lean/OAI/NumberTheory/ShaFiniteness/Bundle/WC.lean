module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Interval
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Modify
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral

/-!
# Real weak curves

Import `OAI.NumberTheory.ShaFiniteness.Bundle.WC`. Main namespaces:
```
open Filter OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Stage.Obj OAI.NumberTheory.ShaFiniteness.Tower OAI.NumberTheory.ShaFiniteness.WC WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)
```

* `WC.Data`. W.C cold Stage; W.H v hot Stage; W.motion v, unit 1.
  Full and Bounded throughout.

  Faces `F : W.Face` (`Contour`) have a `skin` comprising `obj : W.C.Obj`,
  `loc v : Tower (W.motion v)`, `red v X : (loc v).Sub` for every cold cut X,
  `red_mono`; face also has `base v : (loc v).Lat`.
  `F.bar v d` (base modulo translate by d), `F.trace v d X` (red in this bar).

  Bundles `A : W.Bundle` have `A.face`, `A.coat : W.Coat A.face`.
  Conversely `c.bundle` on the given face.
  `A.obj`, etc by field notation. `A.deg X : WithBot ℝ` on cuts.
  `A.Good X` if not ⊥, then `Good.price` gives `A.deg X = ↑(A.price X)`.
  Whole `A.mass : ℝ`. `A.Neutral X` degree zero; `A.Semistable`.
  `A.Fee B f k` pole ≤ k (k real); `A.Integral B f` (abbrev) fee 0;
  `A.Rational B f`. `A.Sync B f v g` reduced full graph equals graph of g;

  `A.Spec B f v g` has `sync` and `sends` (bases). Canonical `A.hot B f v`,
  `Sync.hot`, `Spec.hot`, `Sync.unique`, `Spec.unique`.

  Products `A.prod B`, `Bundle.pi A`. Change lattices `A.modify L h`
  (h : ∀ᶠ v in cofinite, L v = A.base v), face `A.face.reset L`.
  `A.sub U h` (h : A.Good U), face `A.face.sub U`. `A.quot U h` similarly.
  `A.interval D N le hd hn` (denominator, numerator, D≤N,
  A.Good D, A.Good N) face `A.face.interval D N le`.

  Lattice modification commutes *definitionally* with all these operations;
  Sync and hot are unchanged definitionally.

* `WC.Laws`. `Spec.bar`, `Spec.defect`. Basic laws class `W.Sound` (assumed
  throughout): `deg_bdd`, `usc`, `rank_red`, `red_top`, `red_bot`, `deg_sub`,
  `deg_quot`, `deg_prod`, `red_prod`, ...

  `integral_*`, `spec_*` (id zero fst snd inl inr incl proj eval single).
  `Fee.comp`, `Fee.add`, `Fee.neg`. `Integral.specialize` gives Spec with hot.
  `Sync.comp`, `Sync.add`, `Sync.neg`, `Sync.carries` (f X ≤ Y implies g carries
  red X into red Y). `Fee.rebate` graded two-cut with arbitrary rebate sum
  bounded locally by specialization defect.

* `WC.Basic`: `deg_top`, mass API; interval definition, `deg_interval`.
  Face iso `transport`, `basisChange`.

* `WC.Grade`: `Fee.grade/map`, `Integral.grade/map` (omit fee),
  `Fee.inverse`, `Integral.inverse`, `Rational.*`, closure Good, ...
* `WC.Spec`: `rank_loc`, `len_trace`. `sync_iff`, `sync_of_le`.
  Sync reflected under injections/surjections; spec API.
* `WC.Exact`, `WC.Interval`: `fee_of_post_mono`, `fee_of_pre_epi`
  reflection. `fee_incl_iff`, `fee_proj_iff`. `Fee.subMap`,
  `quotMap`, `intervalMap` (also `Integral`, `Sync`, `Spec`).
  `red_interval` via Cut.pre. `integral_cls`, `spec_cls`.
* `WC.Modify`: `deg_modify`, `mass_modify`, `fee_modify_iff`,
  `integral_enlarge`, `rational_modify_iff`.
* `WC.Rebate`: `Fee.test`, `Spec.defect_eq_gap`, `defect_eq_stop`.
* `WC.Neutral`: `deg_le_split`. `Semistable.grade`, `trace_grade`, ...

See Stage and Tower guide files for tips about definitional equality.
-/
