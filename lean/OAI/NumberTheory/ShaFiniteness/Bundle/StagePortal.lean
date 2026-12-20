module

public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Swing
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Pi
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Sub

/-!
# Stage portals

Import `OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal`. All in namespace `OAI.NumberTheory.ShaFiniteness`. Recommended
`open Stage Stage.Obj StagePortal` (probably *not* `open Link` to avoid clashes,
e.g. `map_add`).

* `ScoreScale`: `s : ScoreScale I` weighted total and ultralimit over finite
  rows. `s.Free : Prop` free ultrafilter on row indices.
  `s.Reads x a` limit; `s.Bound x` finite; `s.score x` limit if bounded.

* `StagePortal/Defs`: `P : StagePortal s C D` links families `X : ObFam C`
  (abbreviation of `∀ i, (C i).Obj`) to objects `x : D.Obj`.
  For all X bounded (`s.Fits X`: volume bounded on average), some x is
  linked (`P.has`, or `P.base`, `P.root` if a specific choice can help).
  All x arise this way (`P.lift`).

  For `l : P.Link X x`, `m : P.Link Y y`:
  `l.bound : s.Fits X`, `l.cut U`, `l.map m f` transfer cuts/morphisms;
  `l.relink e` postcomposition with target iso.

  `W : P.Swing M N` compatible with motion. `W.mapSemi l m t f hf`
  (input f family of functions; output bundled additive hom).

  `[StagePortalTheory]` class for existence given bounded input stages.
  `StagePortalTheory.create`, `StagePortalTheory.motion`: yields portal,
  bounded strict target, also full if s free.

* `StagePortal/Basic`: links respect lengths and PP calculus.
  `l.cut_surj`; `l.reads_len`, `l.reads_vol`, `l.reads_gap`.
  `l.cut_map m`, `l.cut_comap m`, `l.cut_range m`, `l.cut_ker m`.
  `l.map_comp m n`, `l.injective m` etc. `l.compare l'` canonical iso.
  If D strict: `l.cut_le_iff`, `l.cut_congr'`, `l.map_congr'` (eventually).

* `StagePortal/Swing`: `P.trivialSwing`. `W.mapSemi_pre`,
  `W.mapSemi_post`, `W.twist l t`, `W.image`, `W.sends`.

* `StagePortal/Prod`: `l.prod m`, `l.cut_prod m`, `l.cut_graph m`, etc.
  `StagePortal/Pi`: `Link.pi k`, `Link.cut_pi k`, etc.
  `StagePortal/Sub`: `l.sub U u h` (`h : l.cut U = u`),
  `l.quot`, `l.interval` similarly; `l.map_incl`, `l.map_proj`,
  `l.map_cls`, `l.map_intervalMap` etc.
-/
