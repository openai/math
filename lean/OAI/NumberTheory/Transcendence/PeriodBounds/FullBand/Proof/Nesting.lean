module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Near

/-!
# Nesting and zooming via full bands

*Arithmetic estimates* §E8, following the draft.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

variable [Digit] [StateLaws] {α : Type} {t : Therm} {I : Type} [Finite I]

namespace StateSpace.Proxy

lemma crops {A : Arena} [A.FlagInterpolation] [A.Fold] {x : StateSpace A t I} {p} (h : x.Proxy p) :
    ∃ b : Bond, ∀ n J (h : J ≤ radial n), dist (DigitBand.crop h (p n)) (x.restrict J) ≤ b.fee n := by
  obtain ⟨b, hb⟩ := h.decay
  refine ⟨b, fun n J hJ => ?_⟩
  rw [← AmbientSpace.restrict_le_embed (t := t), dist_comm]
  exact (AmbientSpace.dist_restrict J (StateSpace.lives x) (AmbientSpace.embed_lives _)).trans
    ((le_abs_self _).trans (hb n))

end StateSpace.Proxy

omit [StateLaws] in
lemma converge_deeper [Arena.Facts] {B : Batch α} {X : α → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {u} {x : Raw B X} {y : Raw (B.deepIn u) (fun p => X p.1)} {a b}
    (hx : x.Shows a) (hy : y.Shows b)
    (h : ∀ᶠ i in B.U, Tendsto (fun n => y (i,n)) atTop (𝓝 (x i))) :
    b = a.deeper u := by
  let conv (v : Raw (B.deepIn u) (fun p => X p.1)) :=
    ∀ᶠ i in B.U, Tendsto (fun n => v (i,n)) atTop (𝓝 (x i))
  have c : conv (x.deeper u) := Eventually.of_forall fun _ => tendsto_const_nhds
  have aux : ∀ {v w}, conv v → conv w → v.D w = 0 := by
    intro v w hv hw
    refine Eq.trans (b := B.belowIn u (x.D x)) ?_
      (by rw [hx.D_eq hx, Obj.le_def.mp le_rfl, map_zero])
    apply u.eq_of_tendsto
    filter_upwards [hv,hw] with i hi hj
    have hc := (Arena.continuous_defect (A := B.arena i) (X := X i) id).tendsto (x i,x i)
    have hm := hc.comp (hj.prodMk_nhds hi)
    exact hm
  apply le_antisymm
  · rw [Obj.le_def, ← hy.D_eq (hx.deeper u)]
    exact aux h c
  · rw [Obj.le_def, ← (hx.deeper u).D_eq hy]
    exact aux c h

namespace FullBand

variable [Core] [Robust] {B : Batch α} [B.VanishingBatch]

lemma windowFullIn (a : FullBand B t I) (u) (J : α → DigitBand I) :
    (a.fullIn u).window (fun p => J p.1) = (a.restrict J).deeper u := by
  refine converge_deeper (a.shows.restrict J)
    ((a.shows.fullIn u).window_shows (B.deepIn_radial u J)) ?_
  filter_upwards [a.shows.live.localized.proxy u] with i hi
  obtain ⟨b,hb⟩ := hi.crops
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b.tendsto_fee
  filter_upwards [(J i).eventually_radial] with n hn
  rw [Raw.window_apply _ _ _ hn]
  exact hb n _ hn

lemma windowRestrict (a : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    (a.restrict K).window J = a.restrict J := by
  apply (Obj.deeper_eq_deeper default).mp
  rw [Obj.deeper_window _ h, ← windowFullIn, ← windowFullIn]
  apply Obj.window_window (B.deepIn_radial _ _)
  exact ((default : Inner α).rk B.U).tendsto.eventually h

end FullBand

omit [Digit] in
public theorem nesting_holds [FullBand.Core] [FullBand.Robust] : FullBand.Nesting where
  crop_proxy := StateSpace.Proxy.crops
  window_fullIn := FullBand.windowFullIn
  window_restrict := FullBand.windowRestrict

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open LimitStates Set
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]

section purity

variable [Core] (u : Inner α) {x y : FullBand B t I}

lemma local_neighbor (h : x.Local y) : (x.fullIn u).Neighbor (y.fullIn u) := by
  obtain ⟨c,hc⟩ := h
  constructor <;> refine ⟨c, ?_⟩
  · rw [fullIn_D, ← B.belowIn_real u, B.belowIn_le]
    exact (le_add_of_nonneg_right (D_nonneg ..)).trans hc
  · rw [fullIn_D, ← B.belowIn_real u, B.belowIn_le]
    exact (le_add_of_nonneg_left (D_nonneg ..)).trans hc

lemma saturation_iff (h : x.Local y) :
    x.Saturated y ↔ Obj.SaturatedEdge t.l t.u (x.fullIn u) (y.fullIn u) := by
  constructor
  · intro hs
    refine ⟨fullIn_band .., fullIn_band .., (fullIn_le_fullIn ..).mpr hs.le, local_neighbor u h, ?_⟩
    rw [fullIn_sq, hs.sq, B.belowIn_real_mul, fullIn_length_sub]
    rfl
  · intro hs
    refine ⟨(fullIn_le_fullIn ..).mp hs.le, h, (B.belowIn_eq u).mp ?_⟩
    rw [B.belowIn_real_mul, ← fullIn_sq, hs.gap, fullIn_length_sub]
    rfl

end purity

omit [Digit] in
public theorem propagation_holds [Core] : Propagation where
  pure_iff h := forall_congr' fun u => ((saturation_iff u h.finite).mp h).pure_iff
  saturated ha hb h k := (saturation_iff default k).mpr <|
    (ha _).fullEdge (hb _) ((fullIn_le_fullIn ..).mpr h) (local_neighbor _ k)

namespace IntoLens

variable [Nesting] (u : Inner α) {J : α → DigitBand I} {a b : FullBand B t I}

public lemma reflects :
    LimitStates.Retains (Obj.window (fun p => J p.1)) (a.fullIn u) (b.fullIn u) ↔ a.Retains b J := by
  rw [LimitStates.Retains, window_fullIn, window_fullIn, Obj.length_deeper, Obj.length_deeper,
    fullIn_length_sub, ← map_sub, B.belowIn_eq, FullBand.Retains]

lemma focus (h : a.Retains b J) {x y}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : x.Focus y J := by
  let u : Inner α := default
  have p := Tuned.window (B.deepIn_radial u J)
  have r := (reflects u).mpr h
  let fx := (fun z : FullBand B t I => z.fullIn u)
  have m : Monotone fx := fun _ _ h => (fullIn_le_fullIn ..).mpr h
  have hx : x.fullIn u ∈ Icc (a.fullIn u) (b.fullIn u) := m.mapsTo_Icc hx
  have hy : y.fullIn u ∈ Icc (a.fullIn u) (b.fullIn u) := m.mapsTo_Icc hy
  constructor
  · exact (reflects u).mp (p.joint.length_sub r hy hx)
  · simpa only [window_fullIn, Obj.D_deeper, fullIn_D, B.belowIn_eq] using p.joint.D_eq r hx hy
  · intro s hs
    simpa only [window_fullIn, ← Obj.deeper_shift, Obj.D_deeper, fullIn_Dshift _ _ _ hs, B.belowIn_eq]
      using p.D_shift r hx hy hs
  · intro h
    simpa only [window_fullIn, Obj.sq_deeper, fullIn_sq, B.belowIn_eq] using p.sq r hx hy (local_neighbor u h)
  · simpa only [window_fullIn, Obj.deeper_le_deeper, fullIn_le_fullIn] using p.joint.le_iff r hx hy
  · simpa only [← fullIn_inf, window_fullIn, ← Obj.deeper_inf, Obj.deeper_eq_deeper] using p.joint.inf r hx hy
  · simpa only [← fullIn_sup, window_fullIn, ← Obj.deeper_sup, Obj.deeper_eq_deeper] using p.joint.sup r hx hy

lemma zoom : Zoom B t I where
  focus := focus
  restrict_Dshift_le a b J s hs := by
    let u : Inner α := default
    have h := B.deepIn_radial u J
    have g := Obj.D_window h ((a.fullIn u).shift (-s)) (b.fullIn u)
    rwa [Obj.window_shift h, window_fullIn, window_fullIn, ← Obj.deeper_shift,
      Obj.D_deeper, fullIn_Dshift _ _ _ hs, B.belowIn_le] at g
  restrict_D_mono a b _ _ h := by
    rw [← window_restrict a h, ← window_restrict b h]
    exact Obj.D_window h ..
  restrict_sq_mono a b _ _ h := by
    rw [← window_restrict a h, ← window_restrict b h]
    exact Obj.sq_window h ..
  excess_mono a J K h := by
    simpa only [excess, window_restrict a h, Obj.window_anchor h] using
      (Tuned.window h).joint.length_sub_le (a.band_restrict K).lower
  excess_sub_le a J K h := by
    have v := (Tuned.window h).joint.length_sub_le (a.band_restrict K).upper
    rw [Obj.window_anchor h, window_restrict a h, Obj.length_anchor, Obj.length_anchor] at v
    rw [excess_eq, excess_eq, Therm.width, map_sub]
    linarith only [v]

end IntoLens

omit [Digit] in
public theorem nestingBound_holds [Nesting] : Lens where
  zoom _ _ _ _ := IntoLens.zoom

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand
