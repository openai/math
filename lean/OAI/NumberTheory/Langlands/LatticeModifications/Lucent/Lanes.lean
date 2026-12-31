module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Dome

/-!
# Spectral locality from planar tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal MeasureTheory
open scoped Pointwise
variable {ι : Type} [Fintype ι]
variable {C D E : Ac} [Abel C] [EMeasured C] [Abel D] [EMeasured D] [Abel E] [EMeasured E]
variable {X : C} {Y : D} {Z : E} {a : Shutter X} {b : Shutter Y} {c : Shutter Z}

section
variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  [Lattice N] [BoundedOrder N] {R : RAM Lᵒᵈ Mᵒᵈ Nᵒᵈ}

lemma loosen (R : RAM Lᵒᵈ Mᵒᵈ Nᵒᵈ) {x x' : L} {y y' : M} {z z' : N}
    (h : R.rel x y z) (hx : x ≤ x') (hy : y ≤ y') (hz : z' ≤ z) :
    R.rel x' y' z' := R.mono h hx hy hz

/-- Crop a test to three compatible layers. -/
lemma crop {x₀ x₁ x : L} {y₀ y₁ y : M} {z₀ z₁ z : N}
    (hx : x₀ ≤ x₁)
    (h : R.rel x y z)
    (lo : R.rel x₀ y₀ z₀)
    (left : R.rel x₁ y₀ z₁)
    (right : R.rel x₀ y₁ z₁) :
    R.rel (show L from (x₀ ⊔ x) ⊓ x₁) (show M from (y₀ ⊔ y) ⊓ y₁)
      (show N from (z₀ ⊔ z) ⊓ z₁) := by
  have full : R.rel (show L from x₀ ⊔ x) (show M from y₀ ⊔ y) (show N from z₀ ⊔ z) :=
    R.inf (R.mono lo (show x₀ ≤ _ from le_sup_left) (show y₀ ≤ _ from le_sup_left) le_rfl)
      (R.mono h (show x ≤ _ from le_sup_right) (show y ≤ _ from le_sup_right) le_rfl)

  exact R.sup_right
    (R.sup_left (loosen R full le_rfl le_rfl inf_le_left)
      (loosen R left le_rfl le_sup_left inf_le_right))
    (loosen R right (le_inf le_sup_left hx) le_rfl inf_le_right)

end
namespace Lanes

open Metric

private lemma chain {s : Set (ι → ℝ)} (hs : IsCompact s)
    (f : Set (ι → ℝ) → Prop)
    (ini : f ∅)
    (mono : ∀ a, MeasurableSet a → s ⊆ a → f a → f s)
    (union : ∀ a b, MeasurableSet a → MeasurableSet b → f a → f b → f (a ∪ b))
    {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ x ∈ s, f (ball x δ)) : f s := by
  obtain ⟨a, hsa, ha, hf⟩ : ∃ a, s ⊆ a ∧ MeasurableSet a ∧ f a := by
    refine hs.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, Subset.rfl, MeasurableSet.empty, ini⟩
    · rintro _ _ h ⟨a, ha, h'⟩; exact ⟨a, h.trans ha, h'⟩
    · rintro _ _ ⟨a, ha, ma, fa⟩ ⟨b, hb, mb, fb⟩

      exact ⟨_, union_subset_union ha hb, ma.union mb, union a b ma mb fa fb⟩
    · intro x hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), _, Subset.rfl,
        measurableSet_ball, small x hx⟩
  exact mono a ha hsa hf

private lemma separates (x y z : ι → ℝ) (h : x + y ≠ z) :
    ∃ u p q, p < u ⬝ᵥ x ∧ q < u ⬝ᵥ y ∧ u ⬝ᵥ z + 1 < p + q := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i + y i - z i ≠ 0 :=
    not_forall.mp fun hf => h (funext fun i => sub_eq_zero.mp (hf i))
  let k := 4 / (x i + y i - z i)
  refine ⟨Pi.single i k, k * x i - 1, k * y i - 1, ?_⟩
  simp only [single_dotProduct]
  exact ⟨sub_lt_self _ one_pos, sub_lt_self _ one_pos,
    by linarith [show k * (x i + y i - z i) = 4 from div_mul_cancel₀ _ hi]⟩

private def packet (A : Spectrum a ι) (u : ι → ℝ) (p : ℝ) :=
  (A.mask ∅ ⊔ A.plane u p) ⊓ A.mask univ

private lemma lt (A : Spectrum a ι) {s} (hs : MeasurableSet s)
    {u p} (h : ∀ x ∈ s, p < u ⬝ᵥ x) : packet A u p ≤ A.mask sᶜ := by
  rw [packet, A.mask_empty, A.mask_univ]

  rw [A.le_iff (A.inf (A.sup (A.read_const _) (A.read_plane ..)) (A.read_const _))
    (A.read_mask hs.compl)]
  refine .of_forall fun x => ?_
  rw [Pi.inf_apply, Pi.sup_apply]
  by_cases hx : x ∈ s
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
    exact inf_le_of_left_le (sup_le le_rfl (sub_nonpos.mpr (h _ hx).le))
  · rw [indicator_of_mem (mem_compl hx)]
    exact inf_le_right

private lemma gt (A : Spectrum a ι) {s} (hs : MeasurableSet s)
    {u p} (h : ∀ x ∈ s, u ⬝ᵥ x + 1 < p) : A.mask s ≤ packet A u p := by
  rw [packet, A.mask_empty, A.mask_univ]
  rw [A.le_iff (A.read_mask hs)
    (A.inf (A.sup (A.read_const _) (A.read_plane ..)) (A.read_const _))]
  refine .of_forall fun x => ?_
  rw [Pi.inf_apply, Pi.sup_apply]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact le_inf (le_sup_of_le_right (by linarith [h x hx])) le_rfl
  · rw [indicator_of_notMem hx]
    exact le_inf le_sup_left zero_le_one

variable (A : Spectrum a ι) (B : Spectrum b ι) (F : Spectrum c ι)
  (R : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ)
  (test : ∀ u p q, R.rel (A.plane u p) (B.plane u q) (F.plane u (p+q)))

include test

private lemma supportCompact {s t l}
    (hs : IsCompact s) (ht : IsCompact t) (hl : IsCompact l) (hd : Disjoint (s + t) l) :
    R.rel (A.mask sᶜ) (B.mask tᶜ) (F.mask l) := by
  have lo : R.rel (A.mask ∅) (B.mask ∅) (F.mask ∅) := by
    simpa [Spectrum.mask_empty] using test 0 0 0
  have left : R.rel (A.mask univ) (B.mask ∅) (F.mask univ) := by
    simpa [Spectrum.mask_empty, Spectrum.mask_univ] using test 0 1 0
  have right : R.rel (A.mask ∅) (B.mask univ) (F.mask univ) := by
    simpa [Spectrum.mask_empty, Spectrum.mask_univ] using test 0 0 1
  let patch (k : (ι → ℝ) × ℝ × ℝ) :=
    {x | k.2.1 < k.1 ⬝ᵥ x} ×ˢ ({y | k.2.2 < k.1 ⬝ᵥ y} ×ˢ {z | k.1 ⬝ᵥ z + 1 < k.2.1 + k.2.2})
  obtain ⟨δ, hδ, small⟩ := lebesgue_number_lemma_of_metric (hs.prod (ht.prod hl))
    (c := patch) (by
      intro k
      have hc : Continuous (k.1 ⬝ᵥ ·) := by unfold dotProduct; fun_prop
      exact (isOpen_lt continuous_const hc).prod ((isOpen_lt continuous_const hc).prod
        (isOpen_lt (hc.add continuous_const) continuous_const))) (by
      rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
      obtain ⟨u, p, q, h⟩ := separates x y z (disjoint_left.mp hd ⟨x,hx,y,hy,·⟩ hz)

      exact mem_iUnion.mpr ⟨⟨u,p,q⟩, h⟩)
  have ms := hs.measurableSet
  have mt := ht.measurableSet
  have ml := hl.measurableSet
  refine chain hs (fun s => R.rel (A.mask sᶜ) (B.mask tᶜ) (F.mask l)) ?_ ?_ ?_ hδ ?_
  · rw [compl_empty]
    exact loosen R left le_rfl
      (B.mask_mono MeasurableSet.empty mt.compl (empty_subset _))
      (F.mask_mono ml MeasurableSet.univ (subset_univ _))
  · exact fun _ ha h hf => loosen R hf
      (A.mask_mono ha.compl ms.compl (compl_subset_compl.mpr h)) le_rfl le_rfl
  · intro _ _ ha hb fa fb
    rw [compl_union, A.mask_inter ha.compl hb.compl]
    exact R.sup_left fa fb
  intro x hx
  have mx : MeasurableSet (ball x δ) := measurableSet_ball
  refine chain ht (fun t => R.rel (A.mask (ball x δ)ᶜ) (B.mask tᶜ) (F.mask l)) ?_ ?_ ?_ hδ ?_
  · rw [compl_empty]
    exact loosen R right
      (A.mask_mono MeasurableSet.empty mx.compl (empty_subset _)) le_rfl
      (F.mask_mono ml MeasurableSet.univ (subset_univ _))
  · exact fun _ ha h hf => loosen R hf le_rfl
      (B.mask_mono ha.compl mt.compl (compl_subset_compl.mpr h)) le_rfl
  · intro _ _ ha hb fa fb
    rw [compl_union, B.mask_inter ha.compl hb.compl]
    exact R.sup_right fa fb
  intro y hy
  have my : MeasurableSet (ball y δ) := measurableSet_ball
  refine chain hl (fun l => R.rel (A.mask (ball x δ)ᶜ) (B.mask (ball y δ)ᶜ) (F.mask l)) ?_ ?_ ?_ hδ ?_

  · exact loosen R lo
      (A.mask_mono MeasurableSet.empty mx.compl (empty_subset _))
      (B.mask_mono MeasurableSet.empty my.compl (empty_subset _)) le_rfl
  · exact fun _ ha h hf => loosen R hf le_rfl le_rfl (F.mask_mono ml ha h)
  · intro _ _ ha hb fa fb
    rw [F.mask_union ha hb]
    exact R.inf fa fb
  intro z hz
  obtain ⟨⟨u,p,q⟩, h⟩ := small (x,y,z) ⟨hx, hy, hz⟩
  have mid : R.rel (packet A u p) (packet B u q) (packet F u (p+q)) :=
    crop (A.mask_mono MeasurableSet.empty MeasurableSet.univ (empty_subset _))
      (test u p q) lo left right
  refine loosen R mid (lt A mx ?_) (lt B my ?_) (gt F measurableSet_ball ?_)
  · exact fun x' hx' => (h (a := (x',y,z)) (by simpa [mem_ball, Prod.dist_eq, hδ] using hx')).1
  · exact fun y' hy' => (h (a := (x,y',z)) (by simpa [mem_ball, Prod.dist_eq, hδ] using hy')).2.1
  · exact fun z' hz' => (h (a := (x,y,z')) (by simpa [mem_ball, Prod.dist_eq, hδ] using hz')).2.2

omit test in
/-- Directed closedness in the extended gaps. -/
def Closed :=
  ∀ (x : Sb X) (y : Sb Y) (z : Sb Z),
    (∀ ε : ℝ, 0 < ε → ∃ (a : Sb X) (b : Sb Y) (c : Sb Z),
      R.rel a b c ∧ (elen C).eGap a x < ENNReal.ofReal ε ∧
        (elen D).eGap b y < ENNReal.ofReal ε ∧ (elen E).eGap z c < ENNReal.ofReal ε) →
    R.rel x y z

lemma support (closed : Closed R) {s t l}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hl : MeasurableSet l)
    (hd : Disjoint (s + t) l) :
    R.rel (A.mask sᶜ) (B.mask tᶜ) (F.mask l) := by
  refine closed _ _ _ ?_
  intro ε hε
  have h := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨x, hx, cx, mx⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top A.μ s) h
  obtain ⟨y, hy, cy, my⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top B.μ t) h
  obtain ⟨z, hz, cz, mz⟩ := hl.exists_isCompact_sdiff_lt (measure_ne_top F.μ l) h
  refine ⟨_, _, _, supportCompact A B F R test cx cy cz
    (hd.mono (add_subset_add hx hy) hz), ?_⟩
  rw [A.eGap_mask cx.measurableSet.compl hs.compl,
    B.eGap_mask cy.measurableSet.compl ht.compl, F.eGap_mask hl cz.measurableSet,
    compl_sdiff_compl, compl_sdiff_compl]
  exact ⟨mx, my, mz⟩

variable {K : Set (ι → ℝ)} {o : Venue K} {m n p q r : ℝ} {A B F}

lemma splits (closed : Closed R) (x : Dome A o m p) (y : Dome B o n q)
    (z : Dome F o (m+n) r) : Screen.Splits x.screen y.screen z.screen R where
  total := rfl
  support hs ht hl hd := support A B F R test closed (o.preMeas hs) (o.preMeas ht) (o.preMeas hl)
    (disjoint_left.mpr (by
      rintro _ ⟨a, ha, b, hb, rfl⟩ hab
      exact disjoint_left.mp hd ⟨_, ha, _, hb, (map_add o.canvas a b).symm⟩ hab))

end Lanes

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
