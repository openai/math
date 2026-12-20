module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Iso
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Shift
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Quot
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pi

/-!
# Tower API

Two-sided complete modules, with finite observations in a Stage.
See also the Stage API overview (`OAI.NumberTheory.ShaFiniteness.Bundle.Stage`).

All in namespace `OAI.NumberTheory.ShaFiniteness`. Recommend
`open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.ShaFiniteness.Tower`,
qualify ambiguous names `Tower.Hom`, `Obj.Hom`, etc.
(`Sub` may clash with root. `Tower.Sub`.)

* `Tower/Motion`: `H : Stage`, `M : H.Motion`, ambient semilinearity.
  `M.unit : ℝ` unit of mass in `H` to normalize indices/ranks. `M.pos`.
  `H.trivialMotion u hu`: no twist.
* `Tower/Core`: `T : Tower M`. Full elements `x : T`.
  `T.suf a : AddSubgroup T` decreasing real chain.
  `T.roll s : T ≃+ T` translates right, additive action.
  `T.bar a b : H.Obj`, `T.see a b : T.suf a →+ T.bar a b`
  quotient mod tail b (also if b≤a: zero bar). `T.surj a b`,
  `T.see_eq_zero`, `T.see_eq_see`. `T.trim ha hb` canonical maps.
  `T.slide s a b` roll on bars (onto shifted bar).
  `T.rank` volume bar [0,1] in units of M.

* `Tower/Hom`: `f : T ⟶ₜ S` (Hom), `map_add`, `f.map_roll`, Safe
  = induces maps locally on bars. `T.id`, `g.comp f`.
  `Tower/Iso`: `T ≅ₜ S`. `T.rollHom s` if trivialMotion.
* `Tower/Read`: PP calculus for `T.Reads X P` (locally observable
  open relations with a finite object X) and `T.Adm P` (visible
  on all bars). `Adm.project`: combine to give cut by quantifying
  a bounded variable.
* `Tower/Lat`: `L : T.Lat` lattice (stable under roll ≥0) with
  `L.sg : AddSubgroup T`, `x ∈ L`. `L.adm`, `L.rolls`, `L.lower`,
  `L.upper` vs suffixes. `L.down s` translate. `Lat.roll_mem_down`.
  `T.tail a : T.Lat`, `0 = T.tail 0`.
  `U : T.Sub` closed admissible full subgroup stable under
  all rolls, `U.sg` etc analogous.
  `f.Sends L N` for Lat, `f.Carries U V` for Sub.
* `Tower/Window`: `L.window K : H.Obj` models L/(L∩K).
  `L.cls K : L.sg →+ L.window K`. `L.cls_surj K`, `cls_eq_zero`,
  `cls_eq_cls`. `f.win h k` induced map.
  `U.cut L K`: intersection of U with L shown in the window.
  `U.idx L K`: signed index restricted to U, units of M.
  `L.pane K` chosen Pane witness; `L.reads_cls K`.
* `Tower/Slide`: `Pane.iso` identifies windows,
  `L.rollWin K s` roll, `T.tailIso` vs bars.
* `Tower/Length`, `Tower/Shift`: `ShiftLat T.Lat`.
  `Lat.idx_eq`, `Lat.vol_window` = M.unit * gap.
  `Lat.trim h k`. `Lat.capped`. `shift L s` = L.down (-s).
  `Lat.vol_down` volume, `vol_bar`.
* `Tower/Sub`, `Tower/Quot`:
  `U.sub : Tower M` subtype, `U.incl`, `U.subLat L`,
  `U.subSub V h` (V ≤ U). `U.rank` of `U.sub`.
  `U.quot`, `U.proj`, `U.quotLat L`, `U.quotSub V h` (U ≤ V).
* `Tower/Prod`, `Tower/Pi`: `T ×ₜ S`, `Tower.pi A`.
  `T.fst S`, `T.snd S`, `T.inl S`, `T.inr S`, `f.prod`,
  `Tower.eval A i`, `Tower.single A i`, `Tower.Hom.pi`.
  `Lat.prod`, `Lat.pi`, `Sub.prod`, `Sub.pi`.

See Stage overview also for tips (element defeq).
`simp -index only [..]`, `simpa using!` may be useful.
-/
