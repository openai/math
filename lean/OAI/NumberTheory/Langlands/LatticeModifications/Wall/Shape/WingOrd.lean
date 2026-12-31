module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Platform
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment.WingDepth
import Mathlib.Data.Finset.Order

/-! Valuation-ring test for wing local degree. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG CategoryTheory Increment

variable {R : Roster} {S : Shape R} (k : ℕ) {l : ℕ} [NeZero l]

section
variable [NeZero k]

def spanWing (x : S.FullMat (baseAlg R.k)) : S.loft l ⟶ R.meadow (S.Wing l) :=
  flight l k x l ≫ wing (jet l x)

lemma spanWing_zero (x : S.FullMat (baseAlg R.k)) :
    (spanWing (l := l) k x).app (A := baseAlg R.k) loft.zero = fun _ => 0 := by
  rw [spanWing, Space.comp_app, flight_zero, wing, Space.comp_app, reeds_center]
  rfl

end

private lemma min_test {A : Type} [CommRing A] [IsDomain A] {ι : Type} [Finite ι]
    (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {p : ℕ} (hp : 1 < p)
    (x y : ι → A) (hx : ∀ i, ¬IsUnit (x i))
    (h : ∀ a, (∀ i, a ∣ x i) → ∀ b, b ∣ a ^ p → ((∀ i, b ∣ x i) ↔ ∀ i, b ∣ y i)) :
    ∀ b, (∀ i, b ∣ x i) ↔ ∀ i, b ∣ y i := by
  cases isEmpty_or_nonempty ι
  · simp
  have ha : ∃ i, ∀ j, x i ∣ x j := by
    classical
    let : Preorder ι := {
      le := fun i j => x i ∣ x j
      le_refl := fun _ => dvd_refl _
      le_trans := fun _ _ _ => dvd_trans }
    obtain ⟨i,_,hi⟩ := exists_minimal_of_wellFoundedLT (fun _ : ι => True) ⟨Classical.ofNonempty, trivial⟩
    exact ⟨i,fun j => (total _ _).elim id (fun hj => hi trivial hj)⟩
  obtain ⟨i,hi⟩ := ha

  intro b
  rcases total b (x i ^ p) with hb|hb
  · exact h _ hi _ hb
  by_cases h0 : x i = 0
  · exact h _ hi _ (by simp [h0, zero_pow (by omega : p ≠ 0)])
  have bad (t : x i ^ p ∣ x i) : False := by
    have t₂ : x i ^ 2 ∣ x i := (pow_dvd_pow _ hp).trans t
    obtain ⟨u,hu⟩ := t₂
    apply hx i
    rw [isUnit_iff_exists_inv]
    refine ⟨u,mul_left_cancel₀ h0 ?_⟩
    rwa [mul_one, ← mul_assoc, ← sq,eq_comm]
  exact ⟨fun h₁ => (bad (hb.trans (h₁ i))).elim,
    fun h₂ => (bad ((h _ hi _ dvd_rfl).mpr (fun j => hb.trans (h₂ j)) i)).elim⟩


private lemma core_test {A : R.Alg} [PerfectRing A R.p] [IsDomain A]
    {ι : Type} [Finite ι]
    (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (x y : ι → R.Coord A)
    (h : ∀ i, ¬ IsUnit (core.proj R.p A (x i)))
    (test : ∀ a, (∀ i, a ∣ x i) →
      ∀ b, b ∣ a ^ R.p → ((∀ i, b ∣ x i) ↔ ∀ i, b ∣ y i))
    (b : A) :
    (∀ i, b ∣ core.proj R.p A (x i)) ↔ ∀ i, b ∣ core.proj R.p A (y i) := by
  refine min_test total R.prime.out.one_lt _ _ h ?_ b
  let f : R.Coord A ≃+* A := RingEquiv.ofBijective
    (core.proj R.p A).hom.toRingHom
    ((isIso_iff_bijective ((CategoryTheory.forget _).map (core.proj R.p A))).mp inferInstance)
  intro a ha z hz
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨z,rfl⟩ := f.surjective z
  change ∀ d, f a ∣ f (x d) at ha
  change (∀ d, f z ∣ f (x d)) ↔ ∀ d, f z ∣ f _
  rw [← map_pow] at hz
  simp only [map_dvd_iff] at ha hz ⊢
  exact test _ ha _ hz

section
variable [NeZero k]

private lemma span_cond {A : R.Alg} (x : S.FullMat (baseAlg R.k))
    (v : S.loft l A)
    (a : R.Coord A) (ha : ∀ d, a ∣ v.1 d)
    (b) (hb : b ∣ a ^ R.p) :
    (∀ d, b ∣ v.1 d) ↔ ∀ d, b ∣ (spanWing k x).app v d := by
  rw [spanWing, wing, reeds]
  change _ ↔ ∀ d : S.Wing l, b ∣ decode (
    Matrices.map (R.jetMap l (fromBase A))
      ((jet l x : S.Matrices _)⁻¹) *
    Matrices.map JetRing.of (fly k (twistW R A) (launch x A) v.2)) d.1
  erw [map_inv]
  have eq : Matrices.map (R.jetMap l (fromBase A)) (jet l x) = jet l (launch x A) :=
    map_jet ..
  rw [eq]
  change _ ↔ ∀ d : S.Wing l, b ∣ decode (
    (Matrices.map JetRing.of (launch x A))⁻¹ *
    Matrices.map JetRing.of (fly k (twistW R A) (launch x A) v.2)) d.1
  simp_rw [← map_inv, ← map_mul]
  exact wing_depth _ _ _ ha hb


lemma span_order {A : R.Alg} [PerfectRing A R.p] [IsDomain A]
    (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (x : S.FullMat (baseAlg R.k))
    (v : S.loft l A)
    (h : ∀ d, ¬ IsUnit (core.proj R.p A (v.1 d)))
    (b : A) :
    (∀ d, b ∣ core.proj R.p A (v.1 d)) ↔
      ∀ d, b ∣ core.proj R.p A ((spanWing k x).app v d) := by
  exact core_test total _ _ h (span_cond k x v) _

end

lemma glide_order {A : R.Alg} [PerfectRing A R.p] [IsDomain A]
    (total : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (x : S.FullMat (baseAlg R.k))
    (z : S.Platform l A)
    (h : ∀ d, ¬ IsUnit (core.proj R.p A ((S.pins l).app z d)))
    (b : A) :
    (∀ d, b ∣ core.proj R.p A ((S.pins l).app z d)) ↔
      ∀ d, b ∣ core.proj R.p A ((spanGlide k x).app z d) := by
  refine core_test total _ _ h ?_ b
  intro a ha c hc
  rw [all_pins z (a ∣ ·)] at ha
  rw [all_pins z (c ∣ ·)]
  change _ ↔ ∀ d, c ∣ decode (
    Matrices.map (R.jetMap l (fromBase A))
      ((jet l x : S.Matrices _)⁻¹) *
    Matrices.map JetRing.of (sail k (launch x A * rise z.1) z.2)) d
  erw [map_inv]
  have eq : Matrices.map (R.jetMap l (fromBase A)) (jet l x) =
      Matrices.map JetRing.of (launch x A) :=
    map_jet ..
  rw [eq,← map_inv, ← map_mul]
  rcases eq_or_ne k 0 with rfl|hn
  · rw [sail_still]
    exact joint_depth _ _ _ _ ha.2 hc (.inl rfl) _
  let : NeZero k := ⟨hn⟩
  rw [sail_pos]
  exact joint_depth _ _ _ _ ha.2 hc (.inr rfl) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
