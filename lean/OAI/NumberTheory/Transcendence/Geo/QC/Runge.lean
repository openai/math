module

public import OAI.NumberTheory.Transcendence.Geo.QC.Series
public import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeExhaustion

/-!
# Runge exhaustion for products of concentric annuli
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Laurent
open Set

private def shell (a b : ℝ) : Set ℂ := (‖·‖) ⁻¹' Ioo a b

private lemma shell_conn (a b : ℝ) : IsPreconnected (shell a b) := by
  let f (p : ℝ × Circle) : ℂ := p.1 • (p.2 : ℂ)
  have e : shell a b = f '' ((Ioo a b ∩ Ici 0) ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖,Circle.exp (Complex.arg z)),
        ⟨⟨hz,norm_nonneg _⟩,trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r,t⟩,⟨⟨hr,h0⟩,-⟩,rfl⟩
      change ‖r • (t : ℂ)‖ ∈ Ioo a b
      simpa [norm_smul, abs_of_nonneg (show 0 ≤ r from h0)]
  rw [e]
  exact (((convex_Ioo a b).inter (convex_Ici 0)).isPreconnected.prod isPreconnected_univ).image
    f (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn


namespace Box

variable {ι : Type}

private lemma expand (b : Box ι) (i : ι) {K : Set ℂ}
    (hc : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ b.ax i) :
    ∃ u, K ⊆ u ∧ closure u ⊆ b.ax i ∧ IsCompact (closure u) ∧
      IsOpen u ∧ IsPreconnected u ∧ ∀ z w : ℂ, z ∈ u → ‖z‖ = ‖w‖ → w ∈ u := by
  obtain ⟨z,hz,hz'⟩ := hc.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨w,hw,hw'⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : Icc ‖z‖ ‖w‖ ⊆ Complex.ofReal ⁻¹' b.ax i := by
    intro r h
    obtain ⟨x,hx,hxr⟩ := (b.preconnected i).intermediate_value
      (hk hz) (hk hw) continuous_norm.continuousOn h
    exact b.radial i hx (by simp [abs_of_nonneg ((norm_nonneg _).trans h.1), hxr])
  have ho := (b.isOpen_ax i).preimage Complex.continuous_ofReal
  have le := hz' hw
  obtain ⟨r,lt,hl⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hr (left_mem_Icc.mpr le))))
  obtain ⟨s,gt,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hr (right_mem_Icc.mpr le))))
  have cl : closure (shell r s) ⊆ (‖·‖) ⁻¹' Icc r s :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_norm)
  refine ⟨shell r s, (fun x hx => ⟨lt.trans_le (hz' hx), (hw' hx).trans_lt gt⟩), ?_,
    (isCompact_closedBall 0 s).of_isClosed_subset isClosed_closure
      (fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (cl hx).2)),
    isOpen_Ioo.preimage continuous_norm, shell_conn _ _,
    (fun x y hx e => show ‖y‖ ∈ Ioo r s from e ▸ hx)⟩
  intro x hx
  apply b.radial i (z := (‖x‖ : ℂ)) _ (by simp)
  rcases le_total ‖x‖ ‖z‖ with h|h
  · exact hl ⟨(cl hx).1, h⟩
  rcases le_total ‖x‖ ‖w‖ with h'|h'
  · exact hr ⟨h,h'⟩
  exact hu ⟨h',(cl hx).2⟩

private structure Inside (b : Box ι) where
  box : Box ι
  sub (i) : closure (box.ax i) ⊆ b.ax i
  compact (i) : IsCompact (closure (box.ax i))
  zero (i) : 0 ∈ b.ax i → 0 ∈ box.ax i

private lemma exists_inside (b : Box ι) (K : ι → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hs : ∀ i, K i ⊆ b.ax i) :
    ∃ a : Inside b, ∀ i, K i ⊆ a.box.ax i := by
  let extra (i) := {0} ∩ b.ax i
  let K' (i) := insert (b.refPt i) (K i ∪ extra i)
  choose ax hle hsub hcompact ho hconn hrad using fun i =>
    b.expand i (K := K' i)
      (((hc i).union (((finite_singleton _).subset inter_subset_left).isCompact)).insert _)
      (insert_nonempty ..)
      (insert_subset (b.ref_mem i) (union_subset (hs i) inter_subset_right))
  let a : Box ι := {
    ax := ax
    isOpen_ax := ho
    preconnected := hconn
    radial := fun i => hrad i _ _
    refPt := b.refPt
    ref_mem := fun i => hle i (mem_insert ..)
    ref_ne := b.ref_ne }
  exact ⟨⟨a,hsub,hcompact,fun i h => hle i (.inr (.inr ⟨rfl,h⟩))⟩,
    fun i _ h => hle i (.inr (.inl h))⟩


theorem hasRunge [Fintype ι] (b : Box ι) :
    Nonempty (Analytic.RungeExhaustion b.domain) := by
  have := b.isOpen.locallyCompactSpace
  obtain ⟨K,hc,hK⟩ := (isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace b.domain))
  have hle n : K n ⊆ b.domain := hK ▸ subset_iUnion K n
  obtain ⟨a₀,-⟩ := b.exists_inside (fun _ => ∅) (fun _ => isCompact_empty) (fun _ => empty_subset _)
  choose next hn using fun n (a : Inside b) =>
    b.exists_inside (fun i => closure (a.box.ax i) ∪ (fun z : ι → ℂ => z i) '' K n)
      (fun i => (a.compact i).union ((hc n).image (continuous_apply i)))
      (fun i => union_subset (a.sub i) (image_subset_iff.mpr (fun _ hx => hle n hx i)))
  let a : ℕ → Inside b := Nat.rec a₀ next
  have step n i : closure ((a n).box.ax i) ⊆ (a (n+1)).box.ax i :=
    subset_union_left.trans (hn n (a n) i)
  refine ⟨{
    u := fun n => (a n).box.ax
    isOpen := fun n => (a n).box.isOpen_ax
    compact := fun n => (a n).compact
    step := step
    exhaust := ?_
    approx := ?_
  }⟩

  · refine Subset.antisymm (iUnion_subset fun n _ hx i =>
      (a n).sub i (subset_closure (hx i trivial))) ?_
    intro z hz
    obtain ⟨n,hnz⟩ := mem_iUnion.mp (hK.symm ▸ hz)
    exact mem_iUnion.mpr ⟨n+1, fun i _ => hn n (a n) i (.inr ⟨z,hnz,rfl⟩)⟩
  · intro n f hf ε he
    rw [← domain_eq] at hf
    obtain ⟨g,hg,hg'⟩ := approx b.domain
      (fun z hz i e => (a (n+1)).zero i (e ▸ hz i))
      hf (isCompact_univ_pi (a n).compact) (fun _ hx i => step n i (hx i trivial)) he
    exact ⟨g,hg,fun x hx => hg' x (fun i hi => subset_closure (hx i hi))⟩


/-- Product of punctured and full lines. -/
def standard (s : Set ι) : Box ι where
  ax i := {z | i ∈ s → z ≠ 0}
  isOpen_ax i := by
    by_cases h : i ∈ s
    · simpa [h] using isOpen_ne_fun (continuous_id' (X := ℂ)) (continuous_const (y := 0))
    · simp [h]
  preconnected i := by
    by_cases h : i ∈ s
    · have : IsPreconnected ({0}ᶜ : Set ℂ) := by
        rw [← Complex.range_exp]; exact isPreconnected_range Complex.continuous_exp
      simpa [h] using! this
    · simpa [h] using (isPreconnected_univ (α := ℂ))
  radial _ _ _ hz e := fun hi => norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr (hz hi))
  refPt := 1
  ref_mem _ := fun _ => one_ne_zero
  ref_ne _ := one_ne_zero

lemma mem_standard (s : Set ι) (z) :
    z ∈ (standard s).domain ↔ ∀ i ∈ s, z i ≠ 0 := Iff.rfl

lemma allowed_standard (s : Set ι) (m) :
    (standard s).Allowed m ↔ ∀ i ∉ s, 0 ≤ m i := by
  simp [Allowed, standard]

def polydisk (ι : Type) : Box ι where
  ax _ := Metric.ball 0 1
  isOpen_ax _ := Metric.isOpen_ball
  preconnected _ := (convex_ball _ _).isPreconnected
  radial _ _ _ hz e := mem_ball_zero_iff.mpr (e ▸ mem_ball_zero_iff.mp hz)
  refPt _ := (2:ℂ)⁻¹
  ref_mem _ := by rw [mem_ball_zero_iff]; norm_num
  ref_ne _ := by norm_num


def product {κ : Type} (a : Box ι) (b : Box κ) : Box (ι ⊕ κ) where
  ax := Sum.elim a.ax b.ax
  isOpen_ax := Sum.rec a.isOpen_ax b.isOpen_ax
  preconnected := Sum.rec a.preconnected b.preconnected
  radial := Sum.rec a.radial b.radial
  refPt := Sum.elim a.refPt b.refPt
  ref_mem := Sum.rec a.ref_mem b.ref_mem
  ref_ne := Sum.rec a.ref_ne b.ref_ne

lemma mem_product {κ : Type} (a : Box ι) (b : Box κ) (z) :
    z ∈ (a.product b).domain ↔ z ∘ Sum.inl ∈ a.domain ∧ z ∘ Sum.inr ∈ b.domain :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
    fun h => Sum.rec h.1 h.2⟩

end Box
end QC.Laurent
end OAI.NumberTheory.Transcendence
