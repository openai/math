module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Collapse Lab MvPolynomial
open scoped NNRat

variable {ι : Type} [Finite ι] {E X : Type} [AddCommMonoid E]
    {S : E → X → Prop} {v : E → ι → ℝ}
    {χ Q : X → MvPolynomial ι ℂ} {j : ℕ} {c : ℝ} {pay : Set E}

def rune (l : List (ι → ℝ)) := (l.map (fun x => Euler.dir (rc x))).prod

theorem Collapse.Cost.broaden {F : Set (ι → ℝ)} {a}
    (h : Cost F j a c) {F'} (e : F ⊆ F') :
    Cost F' j a c := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | step _ hx i => exact i.step (e hx)
  | add _ _ i k => exact i.add k
  | smul _ z i => exact i.smul z
  | mono _ h i => exact i.mono h

theorem Collapse.Cost.rune_mul {F : Set (ι → ℝ)} {a}
    (h : Cost F j a c) (l : List (ι → ℝ)) {F' : Set (ι → ℝ)} (e : F ⊆ F') (f : ∀ x ∈ l, x ∈ F') :
    Cost F' (j + l.length) (rune l * a) c := by
  induction l with
  | nil => simpa [rune] using h.broaden e
  | cons x l i =>
    rw [show rune (x::l) = Euler.dir (rc x) * rune l by simp [rune], mul_assoc]
    exact (i (fun y hy => f y (.tail _ hy))).step (f _ (.head _))


theorem Collapse.CanBound.after_rune {r F dep}
    (h : CanBound S v χ Q j c pay r F dep)
    (l : List (ι → ℝ)) {F'} (e : F ⊆ F') (f : ∀ x ∈ l, x ∈ F') :
    CanBound S v χ (fun X => Euler.diff (rune l) (Q X)) (j + l.length) c pay r F' dep := by
  induction h generalizing F' with
  | leaf cost eq =>
    exact .leaf (cost.rune_mul l e f) fun X x => by rw [Euler.diff_mul,eq X x]
  | cover d _ _ i k => exact .cover d (i e f) (k e f)
  | spend d _ _ i k =>
    exact .spend d (i e f)
      (k (Set.insert_subset_insert e) (fun x hx => Set.mem_insert_of_mem _ (f x hx)))

end OAI.NumberTheory.Langlands.LatticeModifications
