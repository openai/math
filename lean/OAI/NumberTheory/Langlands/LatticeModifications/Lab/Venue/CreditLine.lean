module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
# Credits form a linear space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

variable {ι : Type} {L : Lab ι} {V : Venue L}
  {z : ι → ℂ} {x y : V.C.Obj → ℂ} {a b : ℝ}

theorem Funds.zero (V : Venue L) (z) : V.Funds z 0 0 :=
  fun _ => by rw [Pi.zero_apply,norm_zero,zero_mul]

theorem Funds.add (h : V.Funds z a x) (k : V.Funds z b y) :
    V.Funds z (a+b) (x+y) :=
  fun X => by
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h X) (k X))

theorem Funds.smul (h : V.Funds z a x) (r : ℂ) : V.Funds z (‖r‖ * a) (r • x) :=
  fun X => by
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h X) (norm_nonneg _)

theorem Funds.neg (h : V.Funds z a x) : V.Funds z a (-x) :=
  fun X => by rw [Pi.neg_apply,norm_neg]; exact h X

theorem Funds.sub (h : V.Funds z a x) (k : V.Funds z b y) :
    V.Funds z (a+b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

namespace Through

theorem zero (V : Venue L) (z) : V.Through z 0 :=
  ⟨fun _ _ _ _ => (add_zero 0).symm, _, .zero _ _⟩

theorem add (h : V.Through z x) (k : V.Through z y) :
    V.Through z (x+y) := by
  obtain ⟨u,a,f⟩ := h
  obtain ⟨v,b,g⟩ := k
  refine ⟨fun _ _ _ t => ?_, _, f.add g⟩
  simp only [Pi.add_apply,u t,v t]
  exact add_add_add_comm ..

theorem smul (h : V.Through z x) (r : ℂ) : V.Through z (r • x) := by
  obtain ⟨u,a,f⟩ := h
  refine ⟨fun _ _ _ t => ?_, _, f.smul r⟩
  simp only [Pi.smul_apply,u t,smul_add]

theorem neg (h : V.Through z x) : V.Through z (-x) := by
  simpa using h.smul (-1)

theorem sub (h : V.Through z x) (k : V.Through z y) :
    V.Through z (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end Through

def creditLine (V : Venue L) (z : ι → ℂ) : Submodule ℂ (V.C.Obj → ℂ) where
  carrier := {x | V.Through z x}
  zero_mem' := .zero ..
  add_mem' := Through.add
  smul_mem' a _ h := Through.smul h a

@[simp] theorem mem_creditLine : x ∈ V.creditLine z ↔ V.Through z x := .rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
