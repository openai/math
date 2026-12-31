module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Duet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stripe
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Rational reading of relative phase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
variable {R : Arith} {X Y : R.Bundle}

private lemma rkTensor (p : Mor X.gen X.gen) (s : Mor Y.gen Y.gen) :
    (len _).rk (p ⊗ₐ s) = (len _).rk p * (len _).rk s := by
  change rk (p ⊗ₐ s).range = _
  rw [Mor.range_tensor,Sb.tensor]
  change (len _).rk (_ ⊗ₐ _) = _
  rw [(len _).rk_monic (p.range.incl_monic.tensor s.range.incl_monic),len_tObj]
  rfl

variable {r : Reel G X} {s : Reel G Y} {m : Meter (X.tensor Y).Cut (G × G)}

variable (q : LieQuotient G)
def test (p : G × G) := (q.proj p.1,q.proj p.2)
omit [CompactSpace G] [IsTopologicalGroup G] [T2Space G] in
lemma measurable_test : Measurable (test q) :=
  (q.proj.continuous.measurable.comp measurable_fst).prodMk
    (q.proj.continuous.measurable.comp measurable_snd)

variable (M : ThinMesh q.G)

lemma costTile (d : Duet r s m) {n} (i j : Bits M n) {u v a}
    (h : Coupon X (r.proj (q.proj ⁻¹' M.cell n i)) u)
    (g : Coupon Y (s.proj (q.proj ⁻¹' M.cell n j)) v)
    (bound : weight M n i * len _ X.gen * v + u * (weight M n j * len _ Y.gen) ≤ a)
    (mass : weight M n i * len _ X.gen * (weight M n j * len _ Y.gen) ≤ a) :
    Paid (m.map _ (measurable_test q)) (tile M n i j) a := by
  have b k := (M.thin n k).measurableSet
  have t k := (Through.of q (M.thin n k).hasThinBoundary).thin
  have w k : (haarProb G).real (q.proj ⁻¹' M.cell n k) = weight M n k :=
    (haarProb_preserving _ q.proj_surjective).measureReal_preimage (b k).nullMeasurableSet
  have e : MeasurableSet (tile M n i j) := (b i).prod (b j)
  have l := (m.proj_map (measurable_test q) e).trans (d (t i) (t j))
  refine Paid.of_coupon e ?_ ?_
  · rw [l,rkTensor,r.law (t i),s.law (t j),w,w]
    exact mass
  · rw [l]
    refine (h.tensor g).mono ?_
    rw [r.law (t i),s.law (t j),w,w]
    exact bound

lemma bill (d : Duet r s m) :
    ∃ K, Bill (m.map _ (measurable_test q)) M K := by
  obtain ⟨U,-,a⟩ := r.economy q M
  obtain ⟨V,-,b⟩ := s.economy q M
  let x := len _ X.gen
  let y := len _ Y.gen
  have hx : 0 ≤ x := (len _).nonneg _
  have hy : 0 ≤ y := (len _).nonneg _
  refine ⟨U*y+V*x+x*y,fun n => ?_⟩
  obtain ⟨u,g,g'⟩ := a n
  obtain ⟨v,h,h'⟩ := b n
  let cost i := u i*y+v i*x+weight M n i*(x*y)
  have pos₁ i := mul_nonneg (g i).1 hy
  have pos₂ i := mul_nonneg (h i).1 hx
  have pos₃ i := mul_nonneg (weight_nonneg M n i) (mul_nonneg hx hy)
  have pos i : 0 ≤ cost i := add_nonneg (add_nonneg (pos₁ i) (pos₂ i)) (pos₃ i)
  refine ⟨cost,pos,?_,fun i j => costTile q M d i j (g i).2 (h j).2 ?_ ?_⟩
  · simp only [cost,Finset.sum_add_distrib,← Finset.sum_mul,sum_weight,one_mul]
    rw [add_mul, add_mul, mul_right_comm U, mul_right_comm V]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right g' hy)
      (mul_le_mul_of_nonneg_right h' hx))
      (le_mul_of_one_le_right (mul_nonneg hx hy) (by simp))
  · have ci : u i*y ≤ cost i :=
      (le_add_of_nonneg_right (pos₂ i)).trans (le_add_of_nonneg_right (pos₃ i))
    have cj : v j*x ≤ cost j :=
      (le_add_of_nonneg_left (pos₁ j)).trans (le_add_of_nonneg_right (pos₃ j))
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right ci (weight_nonneg ..))
      (mul_le_mul_of_nonneg_right cj (weight_nonneg ..)))
    unfold x y; exact le_of_eq (by ring)
  · have ci : weight M n i * (x*y) ≤ cost i :=
      le_add_of_nonneg_left (add_nonneg (pos₁ i) (pos₂ i))
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (pos j) (weight_nonneg ..)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ci (weight_nonneg ..))
    unfold x y; exact le_of_eq (by ring)

lemma Duet.rat [Meshes] [R.Coherent] (d : Duet r s m)
    {e} (h : Thin e) :
    (X.tensor Y).Rat _ (m.proj (ratio ⁻¹' e)) := by
  obtain ⟨q,f,t,rfl⟩ := h
  obtain ⟨M⟩ := Meshes.supplies q.G
  obtain ⟨_,a⟩ := bill q M d
  have h := a.rat t
  rw [m.proj_map _ (t.measurableSet.preimage measurable_ratio)] at h
  have : ratio ⁻¹' (q.proj ⁻¹' f) = test q ⁻¹' (ratio ⁻¹' f) := by
    ext; simp [ratio,test]
  rwa [this]
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
