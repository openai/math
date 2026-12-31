module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Dip

/-!
# Translating all scores
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum

open CategoryTheory.Langlands
open Real Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {f : Fleet R p} (d : Drum S I) (r : Station I l y) (D : ∀ i, Vox R p (C i))
  (P : Reserve) (A : Badges) (t : d.Tape A)
variable (n : ℕ)

private def plus (Z : Badges) (g s : Badge → ℝ) : Badge → ℝ :=
  fun b => if b ∈ Z then s b + g b else s b

private structure Saturating (Z : Badges) (B ε : ℝ) (i : I) : Prop where
  step {ι : Type} [Fintype ι] (z : Spray r A n i ι)
      (s : ι → Badge → ℝ) (hs : ∀ j, ∀ k ∈ A, |s j k| ≤ B)
      (g : Badge → ℝ) (hg : ∀ k ∈ A, |g k| ≤ B) :
    |z.sale d D P t (fun j => plus Z g (s j))
      - exp (-(∑ b ∈ Z, g b)) * z.sale d D P t s| ≤ ε * z.pot d P t

omit [GenericKit] in
private lemma insert_plus {Z : Badges} {b : Badge} (hb : b ∉ Z) (g s : Badge → ℝ) :
    plus (insert b Z) g s = Function.update (plus Z g s) b (plus Z g s b + g b) := by
  funext k
  by_cases h : k = b <;> simp [plus,h,hb]

variable {r D A}
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [VelocityKit.{0}] [BT.AptAPI.{0}] [MixAPI.{0}] [ScaleScoreAPI]
  (hf : ColorFast r D A U f)

include hf

private theorem ColorFast.fill (B : ℝ) (Z : Badges) (hz : Z ⊆ A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, d.Saturating r D P A t n Z B ε i := by
  induction Z using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards with i
    refine ⟨fun z s _ g _ => ?_⟩
    rw [show (fun j => plus ∅ g (s j)) = s by ext; simp [plus]]
    simpa using mul_nonneg he.le (z.pot_good d P (t := t))
  | @insert b Z hb ih =>
    obtain ⟨hba,hz⟩ := Finset.insert_subset_iff.mp hz
    let δ := ε / 2 / exp B
    filter_upwards [ih hz (by positivity : 0 < δ),
      hf.dip d P t n hba (add_nonneg (abs_nonneg B) (abs_nonneg B))
        (half_pos he)] with i prior h
    refine ⟨fun z s hs g hg => ?_⟩
    let u := fun j => plus Z g (s j)
    have hB : B ≤ |B| + |B| :=
      (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hu j k (hk : k ∈ A) : |u j k| ≤ |B| + |B| := by
      unfold u plus
      split
      · exact (abs_add_le ..).trans (add_le_add
          ((hs j k hk).trans (le_abs_self _)) ((hg k hk).trans (le_abs_self _)))
      · exact (hs j k hk).trans hB
    simp_rw [insert_plus hb]
    rw [Finset.sum_insert hb, neg_add, exp_add, mul_assoc]
    refine (abs_sub_le _ (exp (-g b) * z.sale d D P t u) _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]

    refine (add_le_add (h.shift z u hu _ ((hg b hba).trans hB))
      (mul_le_mul (exp_le_exp.mpr ((neg_le_abs _).trans (hg _ hba)))
        (prior.step z s hs g hg) (abs_nonneg _) (exp_pos _).le)).trans ?_
    rw [← mul_assoc, show exp B * δ = ε/2 by unfold δ; field_simp,
      ← add_mul, add_halves]

omit [MixAPI] [ScaleScoreAPI] [BT.AptAPI] in
public lemma ColorFast.cut_mono (s s' : Badge → ℝ)
    (h : ∀ b ∈ A, s b ≤ s' b) (i : I) (x) :
    d.swatch r (D i) P A t i x s' ≤ d.swatch r (D i) P A t i x s := by
  obtain ⟨v,_,e⟩ := hf.rig.member (hf.mem i)
  rw [← e]
  exact swatch_anti _ _ _ _ _ _ _ h _

public theorem ColorFast.translated (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ {ι : Type} [Fintype ι] (z : Spray r A n i ι)
      (s : ι → Badge → ℝ) (_ : ∀ j, ∀ k ∈ A, |s j k| ≤ B)
      (g : Badge → ℝ) (_ : ∀ k ∈ A, |g k| ≤ B),
    |z.sale d D P t (fun j => s j + g)
      - exp (-(∑ b ∈ A, g b)) * z.sale d D P t s| ≤ ε * z.pot d P t := by
  filter_upwards [hf.fill d P t n B A le_rfl he] with i hi ι _ z s hs g hg
  refine le_trans ?_ (hi.step z s hs g hg)
  apply le_of_eq
  unfold Spray.sale
  have eq (j) : d.swatch r (D i) P A t i (z.x j) (s j + g) =
      d.swatch r (D i) P A t i (z.x j) (plus A g (s j)) := by
    apply le_antisymm <;> apply hf.cut_mono <;> intro b hb <;> simp [plus,hb]
  simp_rw [eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
