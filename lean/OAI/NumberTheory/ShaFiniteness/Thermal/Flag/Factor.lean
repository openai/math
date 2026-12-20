module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Mass
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep
public import Mathlib.Probability.Independence.Integration

/-!
## Restricting fresh probes to a test bin

Old and fresh flats glue, so masses multiply and the probe lattice
maps into the segment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real MeasureTheory

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]
  (S : BlockSystem L) {A B : Set ℕ} {U V : L} {x y : F L} {a : ℝ}

lemma mass_inf (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    (hu : U ∈ S.lattice A) (hv : V ∈ S.lattice B)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (U ⊓ V) = mass a x U * mass a y V := by
  obtain ⟨F,hs,fx,fy,fu,fv⟩ := S.flat_rect h hx hy
    (S.on_indic.mpr hu) (S.on_indic.mpr hv)
  have fuv : indic (U ⊓ V) ∈ F := hs.patch.inf_mem fu fv
  obtain ⟨μ,m⟩ := hs.scores
  have hi := S.indepFun hs m h
    ((S.measurable_score fu (S.on_indic.mpr hu)).mul ((S.measurable_score fx hx).const_mul a).exp)
    ((S.measurable_score fv (S.on_indic.mpr hv)).mul ((S.measurable_score fy hy).const_mul a).exp)
  rw [mass_eq hs m (hs.flat.cadd_mem fx fy) (cx.cadd cy) fuv ha,
    mass_eq hs m fx cx fu ha, mass_eq hs m fy cy fv ha]
  refine (integral_congr_ae ?_).trans
    (hi.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop))
  filter_upwards [m.ae_cadd fx fy, m.ae_ind fu, m.ae_ind fv, m.ae_inf fu fv]
    with ω hxy h₁ h₂ h₃
  have e : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf _ _
  simp only [Pi.mul_apply, e, h₃, hxy, mul_add, exp_add]
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] <;> simp

lemma mass_sort {F} (hs : MaxFlat F) (hx : x ∈ F) (cx : Capped x)
    (hu : indic U ∈ F) (hv : indic V ∈ F) (a : ℝ) :
    mass a x (U ⊓ V) + mass a x (U ⊔ V) = mass a x U + mass a x V := by
  unfold mass pot indic
  rw [ind_inf, ind_sup, ← mul_add, ← mul_add, hs.flat.pair_sort hu hv (heat_mem a hs hx cx)]

lemma flat_seg (x : F L) (I : Seg L) :
    ∃ F, MaxFlat F ∧ x ∈ F ∧ indic I.fst ∈ F ∧ indic I.snd ∈ F := by
  obtain ⟨F,hs,f,g⟩ := chains_flat (antitone_cut x).isChain_range
    (IsChain.pair I.fst_le_snd)
  exact ⟨F,hs, hs.of_cuts fun t => f _ ⟨t,rfl⟩, g _ (by simp), g _ (by simp)⟩

lemma mass_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (I.res V) - mass a (cadd x y) I.fst =
      I.d (mass a x) * mass a y V := by
  obtain ⟨_,hs,fx,fl,fu⟩ := flat_seg x I
  obtain ⟨_,ht,fy,fv⟩ := exists_maxFlat_pair y (indic V)
  obtain ⟨F,hr,f,g⟩ := S.flat h hs.flat ht.flat
  have hi : indic (I.snd ⊓ V) ∈ F :=
    hr.patch.inf_mem (f _ fu (S.on_indic.mpr hu)) (g _ fv (S.on_indic.mpr hv))
  have e := mass_sort hr (hr.flat.cadd_mem (f _ fx hx) (g _ fy hy)) (cx.cadd cy)
    (f _ fl (S.on_indic.mpr hl)) hi a
  rw [← inf_assoc, inf_eq_left.mpr I.fst_le_snd,
    mass_inf S h hx hy hl hv cx cy ha,
    mass_inf S h hx hy hu hv cx cy ha] at e
  rw [Seg.res, inf_comm V]
  unfold Seg.d
  linarith

lemma mass_total_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    I.d (mass a (cadd x y)) = I.d (mass a x) * mass a y ⊤ := by
  simpa [Seg.d] using mass_factor S h hx hy hl hu (S.lattice B).top_mem cx cy ha

lemma mass_res (h : Disjoint A B) (hx : S.On A x)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (ha : a ≠ 0) :
    mass a x (I.res V) - mass a x I.fst = I.d (mass a x) * len V := by
  simpa [mass_zero ha] using
    mass_factor S h hx (S.on_zero B) hl hu hv cx capped_zero ha

lemma res_probe_sup (h : Disjoint A B)
    {I : Seg L} (he : I.snd ∈ S.lattice A)
    (hu : U ∈ S.lattice B) (hv : V ∈ S.lattice B) :
    I.res (U ⊔ V) = I.res U ⊔ I.res V := by
  have e := S.on_indic.mpr he
  obtain ⟨_,hs,fe,fu,-,fv⟩ := S.flat_rect h e (S.on_indic.mpr hu) e (S.on_indic.mpr hv)
  have d : I.snd ⊓ (U ⊔ V) = I.snd ⊓ U ⊔ I.snd ⊓ V := hs.patch.distrib fe fu fv
  unfold Seg.res
  rw [inf_comm, d, inf_comm U, inf_comm V]
  rw [sup_sup_sup_comm I.fst, sup_idem]

omit [FlagTheory.{u}] in
lemma Seg.res_res {T : Type*} [Lattice T] [IsModularLattice T]
    {J I : Seg T} (h : J ≤ I) (x : T) :
    J.res (I.res x) = J.res x := by
  unfold res
  rw [sup_inf_assoc_of_le _ (h.1.trans J.fst_le_snd), inf_assoc, inf_eq_right.mpr h.2,
      ← sup_assoc, sup_eq_left.mpr h.1]

end OAI.NumberTheory.ShaFiniteness.Thermal
