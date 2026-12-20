/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Eng.Marker
public import OAI.NumberTheory.RankCircuits.SQ.Eng.ShiftLens
public import OAI.NumberTheory.RankCircuits.SQ.Travel
public import OAI.NumberTheory.RankCircuits.Weave.Equivariant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} {k : Setup z} {I : Type} {Q : Board z I}

variable {m : Scale} {ε lam b : ℝˢ} {a : Slot}
variable (M : Marker z m)

theorem Board.Fair.good (q : Q.Fair ε) (w : Weather k m ε lam b) (i) :
    (Q.s i).Good m := by
  trop only [q.freq i, q.broad i, q.thickness i, w.movement]

namespace Marker
variable (hm : m < k.g)
include hm

theorem radial {s} (hs : z.Live s) (t) :
    (z.rad s t).comp (M.atSlot s).hom = (M.atSlot s).hom.comp (z.rad s t) := by
  rw [M.eq_ver hs]
  exact z.rad_ver hs (by trop only [M.cheap,hm]) t

theorem cheapJ : k.J.Mod (z.price M.matrix) := by trop only [M.cheap,hm]
theorem cheapf : k.f.Mod (z.price M.matrix) := by trop only [M.cheap,hm]

theorem height_move {Z} {C} (box : Flag.box Z C) (c : m.Mod C) :
    (k.height ((M.glob k).move Z)).val =ₐ[m.v] (k.height Z).val := by
  have h := k.height_ver (M.cheapJ hm) (M.eq_ver k.live_B)
    (box.fits (by trop only [c,hm]))
  xrtrop only [h,hm]

theorem prox_move {Z} {C} (box : Flag.box Z C) (c : m.Mod C) (lam X) :
    prox k lam ((M.glob k).move X) ((M.glob k).move Z) =ₐ[m.v] prox k lam X Z := by
  unfold prox
  rw [Iso.nd_move]
  trop -triggers only [M.height_move hm box c]

theorem portrait_move [Soundness] {s} (hs : s.Good k.f) (X U) :
    k.Portrait s ((M.glob k).move X) ((M.atSlot s).move U) ↔ k.Portrait s X U :=
  k.portrait_ver_iff hs (M.cheapf hm) (M.eq_ver k.live_B)
    (M.eq_ver (by trop only [hs])) X U

theorem energy_move {s} (hs : s.Good m) {U} (box : Flag.box U m.v)
    (cost : m.Mod (k.energy s U).val) :
    m.Mod (k.energy s ((M.atSlot s).move U)).val := by
  have p : (k.body s 0).Budget z.u (k.body s 0) (M.atSlot s).hom
      (2 * z.price M.matrix * s.nu) := by
    rw [M.eq_ver (by trop only [hs,hm])]
    exact k.slot_ver_price (by trop only [hs,hm]) z.u.mod_zero k.ready_coat
      (by trop only [M.cheap,hm])
  have u := p.dg_aut box (by trop only) (by trop only [hm])
  unfold Setup.energy at *
  xrtrop only [hm,hs,M.cheap,u,cost]

end Marker

variable {X Y : k.space.Flag}

theorem Prox.mark (hm : m < k.g) (h : Prox k m ε lam X Y) (box : Y.box m.v) :
    Prox k m ε lam ((M.glob k).move X) ((M.glob k).move Y) := by
  intro Z cap fixed
  let Z' := (M.glob k)⁻¹.move Z
  have e : (M.glob k).move Z' = Z := Iso.move_move_inv ..
  have box' : Z'.box (20 * m.v) := cap.move _
  have fixed' : k.FixedFlag Z' :=
    (k.fixedFlag_ver_iff (M.cheapJ hm) (M.eq_ver k.live_B) _).mp (e.symm ▸ fixed)
  rw [← e]
  trop -triggers only [h Z' box' fixed', M.prox_move hm box (by trop only) lam X,
    M.prox_move hm box' (by trop only) lam X]

namespace Board

variable {xa ya : (z.X a).Flag} {x y : Q.Flags}
variable [Soundness]

theorem Alignment.mark (h : Q.Alignment k m a X xa x)
    (hm : m < k.g) (anchor : Anchor k m a) (good : ∀ i, (Q.s i).Good m)
    (clear : Q.Clear m a) (cross : ∀ i, z.PoolCross a (Q.s i)) :
    Q.Alignment k m a ((M.glob k).move X) ((M.atSlot a).move xa) (M.localFlags x) where
  box := h.box.move _
  anchorBox := h.anchorBox.move _
  mainBox i := (h.mainBox i).move _
  anchor := (M.portrait_move hm (by trop only [anchor.good]) _ _).mpr h.anchor
  main i := (M.portrait_move hm (by trop only [good i,hm]) _ _).mpr (h.main i)
  height := by trop -triggers only [M.height_move hm h.box (by trop only), h.height]
  cost i := M.energy_move hm (good i) (h.mainBox i) (h.cost i)
  pool i := by
    have p := z.shift_pool_nd₁ (by trop only [hm]) (good i) anchor.deep
      (cross i) (clear i) M.cheap (M.eq_ver (cross i).low) (M.eq_ver (cross i).high)
      (h.anchorBox.fits (by trop only)) ((h.mainBox i).fits (by trop only))
    dsimp only at p
    xrtrop only [p,h.pool i,hm]

theorem Valid.mark (h : Q.Valid k m ε lam b a X Y xa ya x y) :
    Q.Valid k m ε lam b a ((M.glob k).move X) ((M.glob k).move Y)
      ((M.atSlot a).move xa) ((M.atSlot a).move ya)
      (M.localFlags x) (M.localFlags y) := by
  have hm := h.weather.scales.2
  have g := h.fair.good h.weather
  exact ⟨h.weather,h.anchor,h.fair,h.clear,h.cross,
    h.first.mark M hm h.anchor g h.clear h.cross,
    h.second.mark M hm h.anchor g h.clear h.cross,
    h.prox.mark M hm h.second.box⟩

variable (h : Q.Valid k m ε lam b a X Y xa ya x y) {L : Q.Flags}
include h

omit [Soundness] in
theorem Ideal.mark (l : Q.Ideal ε y L) :
    Q.Ideal ε (M.localFlags y) (M.localFlags L) where
  nudge i := (l.nudge i).move _
  mean i := by
    unfold Marker.localFlags
    rw [Iso.ntr_move, Iso.ntr_move]
    exact l.mean i
  meanH i := by
    have t := Station.equiv_weave_ntr (h.cross i).high _
      (M.radial h.weather.scales.2 (h.cross i).high)
    unfold Marker.localFlags
    rw [t,t]
    exact l.meanH i

variable [Fintype I] {δ : ℝˢ}

omit [Soundness] in
theorem echoCost_mark (L P) :
    Q.echoCost (M.localFlags y) (M.localFlags L) (M.localFlags P) = Q.echoCost y L P := by
  unfold echoCost
  apply Finset.sum_congr rfl
  intro i _
  have t := Station.equiv_weave_nd (h.cross i).high _
    (M.radial h.weather.scales.2 (h.cross i).high)
  unfold Marker.localFlags hd
  rw [t,t]

theorem Echo.mark (l : Q.Echo k m ε lam b δ X Y y L) :
    Q.Echo k m ε lam b δ ((M.glob k).move X) ((M.glob k).move Y)
      (M.localFlags y) (M.localFlags L) := by
  refine ⟨l.gap, ?_⟩
  intro Z P c clean portraits box boxes near
  have hm := h.weather.scales.2
  obtain ⟨Z,rfl⟩ : ∃ Z', (M.glob k).move Z' = Z := ⟨_,Iso.move_move_inv ..⟩
  obtain ⟨P,rfl⟩ : ∃ P', M.localFlags P' = P :=
    ⟨fun i => (M.atSlot (Q.s i))⁻¹.move (P i), funext fun i => Iso.move_move_inv ..⟩
  rw [Iso.nd_move] at near ⊢
  rw [echoCost_mark M h]
  have cl := (k.cleanFlag_ver_iff (M.cheapf hm) (M.eq_ver k.live_B) c Z).mp clean
  have ps i := (M.portrait_move hm (s := Q.s i) (by trop only [hm,h.fair.good h.weather i])
    Z (P i)).mp (portraits i)
  have cz : Z.box (20 * m.v) := by
    rw [← Iso.move_inv_move Z (M.glob k)]
    exact box.move _
  have cp (i) : (P i).box (20 * m.v) := by
    rw [← Iso.move_inv_move (P i) (M.atSlot (Q.s i))]
    exact (boxes i).move _
  have t := l.bound Z P cl ps cz cp near
  have inv : m.Mod (ε^2/b)⁻¹ := by xtrop only [h.weather.movement,h.weather.slow]
  have z' := M.prox_move hm cz (by trop only) lam X
  have y' := M.prox_move hm h.second.box (by trop only) lam X
  xtrop -triggers only [t,z',y',inv]

end Board

end OAI.NumberTheory.RankCircuits.SQ.Eng
