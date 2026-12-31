module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dock

/-!
# Prepending a step to a dock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Dock

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G} {Q Q' : Osc F}

def Ready (X : Coset n E Q.WB Q.MF) (b : ℝ) (N : ℕ) : Prop :=
  ∃ d : Dock n E Q, d.start = X ∧ d.Pole b ∧ d.len ≤ N

lemma ready_one (N : ℕ) {b : ℝ} (hb : 0 ≤ b) : Ready (Coset.mk Q.WB (1 : Gauge n E Q.MF)) b N :=
  ⟨nil 1,congrArg _ (map_one _),fun i => (pole_nil _ i).mono hb,Nat.zero_le _⟩

lemma Ready.cons {s : Step n E} {t : Tag G.p F.K} {x : Gauge n E Q.MF} {b : ℝ} {N : ℕ}
    (h : Ready (Coset.mk Q.WB (x * s.diag (Q.tag t).merZ)) b N)
    (hx : x.Balanced) (hp : x.Pole b) :
    Ready (Coset.mk Q.WB x) b (N+1) := by
  obtain ⟨d,he,hd,hn⟩ := h
  let d' : Dock n E Q := {
    len := d.len+1
    step := Fin.cons s d.step
    tag := Fin.cons t d.tag
    tail := Fin.cons x d.tail
    lat := by
      intro i
      cases i using Fin.cases with
      | zero => exact he
      | succ i => simpa [← Fin.succ_castSucc] using d.lat i
    last := by
      rw [← Fin.succ_last,Fin.cons_succ]
      exact d.last
    balanced := by
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => rw [Fin.cons_succ]; exact d.balanced i }
  refine ⟨d',rfl,?_,Nat.succ_le_succ hn⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hp
  | succ i => simpa only [d',Fin.cons_succ] using hd i

end Dock
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
