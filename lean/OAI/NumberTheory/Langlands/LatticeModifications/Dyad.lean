module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Lot
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip

/-!
# Product estimate for raw chords

An asymmetric per-rank bill. The second cut might be much larger than
the first; we never pay for it.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
set_option autoImplicit false

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X Y : FB C} {H m e : ℝ}

/-- A pair with gap budget `e` per unit of nominal mass `m`. -/
structure Dyad (H : ℝ) (x y : Sb (gen C X)) (m e : ℝ) : Prop where
  cost : rk x ≤ m
  bill : gap (genRed H x) (genRed H y) ≤ m*e

namespace Dyad
variable {x y : Sb (gen C X)}

lemma nonneg (h : Dyad H x y m e) : 0 ≤ m :=
  (rk_nonneg _).trans h.cost

lemma weaken (h : Dyad H x y m e) {d} (hed : e ≤ d) : Dyad H x y m d :=
  ⟨h.cost, h.bill.trans (mul_le_mul_of_nonneg_left hed h.nonneg)⟩
private lemma move_gap (i : IsoA X Y) :
    gap (genRed H (((gen C).map i.hom).push x)) (genRed H (((gen C).map i.hom).push y))
      ≤ gap (genRed H x) (genRed H y) := by
  rw [genRed_push i.hom_isIso.strictMono, genRed_push i.hom_isIso.strictMono]
  exact Mor.gap_push ..

private lemma move (h : Dyad H x y m e) (i : IsoA X Y) :
    Dyad H (((gen C).map i.hom).push x) (((gen C).map i.hom).push y) m e :=
  ⟨le_trans ((len _).sb_push_monic ((gen C).iso i).hom_monic _).le h.cost,
    le_trans (move_gap i) h.bill⟩

open Rates

variable [LocalCore C]
variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

private lemma pack (h : Dyad H x y m e)
    {z t : Sb (gen C Y)} {n d} (g : Dyad H z t n d) :
    gap (genRed (B := X ⊗ₒ Y) H (x.tensor z))
      (genRed (B := X ⊗ₒ Y) H (y.tensor t)) ≤ (m*n)*(e+d) := by
  rw [genRed_tensor, genRed_tensor]
  let a := genRed H x ⊓ genRed H y
  apply (gap_triangle _ (a.tensor (genRed H z)) _).trans
  rw [show (m*n)*(e+d) = m*e*n + m*(n*d) by ring]
  refine add_le_add ?_ (le_trans (gap_anti_right
    (Sb.tensor_mono (show a ≤ _ from inf_le_right) le_rfl) _) ?_)
  · apply (gap_tensor _ _ _ (killed_win ..)).trans
    have : gap (genRed H x) a ≤ m*e := by
      simp only [gap,a, ← inf_assoc, inf_idem]
      exact h.bill
    exact mul_le_mul this ((thick_genRed ..).trans g.cost)
      (thick_nonneg _) ((gap_nonneg ..).trans this)
  · apply (Rates.gap_tensor_right _ _ _ (killed_win ..)).trans
    exact mul_le_mul ((thick_mono inf_le_left).trans ((thick_genRed ..).trans h.cost))
      g.bill (gap_nonneg ..) h.nonneg

variable [VelocityKit.{0}] {p : Nat.Primes} (q : Vocalist R p C)
  (hr : q.vox.RankLaw)

include hr in
lemma mul {X Y : Lab K} {x y : q.vox.cuts X} {z t : q.vox.cuts Y}
    (h : Dyad H x y m e) {n d} (g : Dyad H z t n d) :
    Dyad H (q.vox.weave.mul x z) (q.vox.weave.mul y t) (m*n) (e+d) := by
  constructor
  · rw [hr.weave.mul]
    exact mul_le_mul h.cost g.cost (rk_nonneg _) h.nonneg
  · change gap (genRed H (q.rep.fiber.sub.mul x z))
      (genRed H (q.rep.fiber.sub.mul y t)) ≤ _
    rw [q.rep.fiber.sub_mul, q.rep.fiber.sub_mul, q.rep.fiber_tensIso]
    exact le_trans (move_gap (q.rep.tensIso X Y)) (pack h g)

include hr in
lemma weave {ι : Type*} [Fintype ι] {A : ι → Lab K} {B}
    (parts : Lab.Parts B A)
    {x y : ∀ i, q.vox.cuts (A i)} {m e : ι → ℝ}
    (h : ∀ i, Dyad H (x i) (y i) (m i) (e i)) :
    Dyad H (q.vox.weave.weave parts x) (q.vox.weave.weave parts y)
      (∏ i, m i) (∑ i, e i) := by
  refine q.vox.weave.weave_induct₂ q.vox.weave parts x y
    (fun s _ u v => Dyad H u v (∏ i ∈ s, m i) (∑ i ∈ s, e i)) ?_ ?_ ?_
  · rw [Finset.prod_empty, Finset.sum_empty]
    exact ⟨hr.weave.unit.le, by simp⟩
  · intro i s hi b u v g
    rw [Finset.prod_cons, Finset.sum_cons]
    exact mul q hr (h i) g
  · intro s b c f u v g
    change Dyad H (q.rep.fiber.sub.act f u) (q.rep.fiber.sub.act f v) _ _
    rw [q.rep.fiber.sub_act,q.rep.fiber.sub_act,q.rep.fiber_gate]
    exact move g _

end Dyad
end OAI.NumberTheory.Langlands.LatticeModifications

