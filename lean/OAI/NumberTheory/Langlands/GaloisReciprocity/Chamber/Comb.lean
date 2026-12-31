module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-! Functional dependence bound for thermal tags. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-- A message within log size b suffices to determine g from f. -/
def Teaches {X A B : Type} (b : ℝ) (f : X → A) (g : X → B) :=
  ∃ (C : Type) (_ : Finite C) (mark : X → C), Real.log (Nat.card C) ≤ b ∧
    ∀ x y, mark x = mark y → f x = f y → g x = g y

namespace Thermal
variable {S : Static} {A B C D : Alphabet} (T : Thermal S)

def Bound :=
  ∀ ⦃A B D⦄ (p : Port A D) (q : Port B D) {b},
    Teaches b p.get q.get → Teaches b q.get p.get →
      dist (T.tag p 1) (T.tag q 1)^2 ≤ 4 * T.rate * b

def Loss (p : Port A D) (q : Port B D) : ℝ :=
  T.mass B - (T.tag p 1).pair (T.tag q 1)

lemma loss_dist (p : Port A D) (q : Port B D) :
    dist (T.tag p 1) (T.tag q 1)^2 = T.Loss p q + T.Loss q p := by
  have x := T.pair_tag_self p 1 1
  have y := T.pair_tag_self q 1 1
  simp only [one_mul, ← Score2.pairing_eq, pairing_self] at x y
  simp only [Loss, ← Score2.pairing_eq]
  rw [pairing_comm (T.tag q 1), pairing, x, y]
  ring

lemma loss_dist_eq (p q : Port A D) :
    dist (T.tag p 1) (T.tag q 1)^2 = 2 * T.Loss p q := by
  rw [loss_dist]
  simp only [Loss, ← Score2.pairing_eq]
  rw [pairing_comm (T.tag q 1), two_mul]

abbrev stock (k : (A.prod B).Gate D) := (Port.left A B).trans k.port
abbrev target (k : (A.prod B).Gate D) := (Port.right A B).trans k.port

lemma stock_cold (k : (A.prod B).Gate D) (t) :
    T.heat D (-t) + T.tag (stock k) t = T.tag (target k) (-t) := by
  unfold stock target
  rw [T.heat_add_tag_eq, neg_add_cancel, T.zero, Screen.zero_adjoin, ← T.run_tag]
  rfl

lemma target_dist (k l : (A.prod B).Gate D) (t) :
    dist (T.tag (target k) (-t)) (T.tag (target l) (-t)) ≤
    dist (T.tag (stock k) t) (T.tag (stock l) t) := by
  rw [← stock_cold, ← stock_cold, ← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  exact (dist_coneAdd_le ..).trans (by simp)

lemma exists_target (p : Port A D) :
    ∃ (B : Alphabet) (k : (B.prod A).Gate D), p = target k := by
  obtain ⟨B,l,rfl⟩ := p.exists_gate
  exact ⟨_, (Lab.Gate.swap B A).trans l, rfl⟩

lemma dist_gate (k : D.Gate D) {b : ℝ}
    (low : ∀ {B} (p : Port B D), T.Loss p (p.trans k.port) ≤ b)
    (p : Port A D) (t) :
    dist (T.tag p t) (T.tag (p.trans k.port) t)^2 ≤ t^2 * (2*b) := by
  have hot {B} (q : Port B D) {u} (hu : 0 ≤ u) :
      dist (T.tag q u) (T.tag (q.trans k.port) u)^2 ≤ u^2 * (2*b) := by
    have e := dist_dilate (T.tag q 1) (T.tag (q.trans k.port) 1) hu
    simp only [Score2.dilate_eq, T.scale_tag _ _ hu, mul_one] at e
    rw [e,mul_pow,loss_dist_eq]
    gcongr
    exact low _
  rcases le_total 0 t with h | h
  · exact hot p h
  obtain ⟨B,l,rfl⟩ := exists_target p
  have d := T.target_dist l (l.trans k) (-t)
  rw [neg_neg] at d
  refine (pow_le_pow_left₀ dist_nonneg d 2).trans ?_
  simpa only [neg_sq] using! hot (stock l) (neg_nonneg.mpr h)

end Thermal
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
