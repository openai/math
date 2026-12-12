module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic

/-!
# Tensoring solutions of positive-primitive presentations

The column-kernel criterion: a solution of the tensor product becomes,
after multiplying by any generator row in one slot, a solution in the
other slot. Thus solution-preserving maps also lift right through tensor.
Careful: the equations themselves after this multiplication must also
vanish on every conditioned row.
-/

@[expose] public noncomputable section

open Function Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PP

variable {X Y Z T : Type}

section
variable [Fintype X] [Fintype Y] {p : PP X} {q : PP Y}

/-- With the input as a matrix, multiply along Y by a single row. -/
def col (q : PP Y) (j : q.K ⊕ Y) (v : T × q.portLayout.port → ℂ) (t : T) : ℂ :=
  (q.gen.mat *ᵥ (fun k => v (t, k))) j

def toCol (q : PP Y) (j : q.K ⊕ Y) (x : X × Y → ℂ) : X → ℂ :=
  Sum.elim (fun _ => 0) (fun y i => x (i, y)) j

theorem sol_prod (p : PP X) (q : PP Y)
    {v : (p.prod q).portLayout.port → ℂ} {x : X × Y → ℂ} :
    (p.prod q).Sol v x ↔ ∀ j, p.Sol (col q j v) (toCol q j x) := by
  simp only [Sol, funext_iff]

  let e : _ ≃ _ := zip p.K X q.K Y
  refine e.forall_congr_left.trans ?_
  rw [forall_comm (α := q.K ⊕ Y), Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change ((p.gen.mat ⊗ₖ q.gen.mat) *ᵥ v) (e (e.symm (i,j))) = _ ↔ _
  rw [e.apply_symm_apply, kron_mulVec]
  cases i <;> cases j <;> rfl

/-- Flipping the two factors. -/
theorem sol_prod_swap (p : PP X) (q : PP Y) (v : p.portLayout.port × q.portLayout.port → ℂ)
    (x : X × Y → ℂ) :
    (p.prod q).Sol v x ↔ (q.prod p).Sol (v ∘ Prod.swap) (x ∘ Prod.swap) := by
  rw [sol_prod, sol_prod]
  simp only [ Sol, funext_iff]
  rw [forall_comm]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have e : (p.gen.mat *ᵥ q.col j v) i = (q.gen.mat *ᵥ p.col i (v ∘ Prod.swap)) j := by
    simp only [col, mulVec, dotProduct, Function.comp_apply, Prod.swap_prod_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm]
  rw [e]
  cases i <;> cases j <;> rfl

end

theorem col_kron [Fintype X]
    (q : PP Y) [DecidableEq q.portLayout.port] (j : q.K ⊕ Y)
    (E : Matrix Z X ℂ) (v : X × q.portLayout.port → ℂ) :
    q.col j ((E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) *ᵥ v)
      = E *ᵥ q.col j v := by
  funext z
  unfold col
  simp_rw [kron_mulVec, one_mulVec]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

theorem toCol_kron [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : PP Y) (j : q.K ⊕ Y) (M : Matrix Z X ℂ) (x : X × Y → ℂ) :
    q.toCol j ((M ⊗ₖ (1 : Matrix Y _ ℂ)) *ᵥ x) = M *ᵥ q.toCol j x := by
  cases j
  · exact (mulVec_zero M).symm
  · funext z; simp [toCol, kron_mulVec]

section

variable [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]
variable {p : PP X} {r : PP Z}
variable {M : Matrix Z X ℂ} {E : Matrix r.portLayout.port p.portLayout.port ℂ}

/-- Lifting a row transformation to the tensor product. -/
theorem Action.prod_left (h : p.Action r M E) (q : PP Y) [DecidableEq q.portLayout.port] :
    (p.prod q).Action (r.prod q) (M ⊗ₖ (1 : Matrix Y _ ℂ))
      (E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) := by
  intro v x hsol
  rw [sol_prod] at hsol ⊢
  intro j
  rw [col_kron, toCol_kron]
  exact h (hsol j)

theorem prod_reflect (h : ∀ v x, p.Sol v x ↔ r.Sol (E *ᵥ v) (M *ᵥ x)) (q : PP Y)
    [DecidableEq q.portLayout.port]
    (v : (p.prod q).portLayout.port → ℂ) (x : X × Y → ℂ) :
    (p.prod q).Sol v x ↔
      (r.prod q).Sol ((E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) *ᵥ v)
        ((M ⊗ₖ (1 : Matrix Y _ ℂ)) *ᵥ x) := by
  rw [sol_prod, sol_prod]
  refine forall_congr' fun j => ?_
  rw [col_kron, toCol_kron]
  apply h

end

theorem sol_prod_assoc [Fintype X] [Fintype Y] [Fintype Z]
    (p : PP X) (q : PP Y) (r : PP Z)
    (v : (p.portLayout.port × q.portLayout.port) × r.portLayout.port → ℂ)
    (x : (X × Y) × Z → ℂ) :
    ((p.prod q).prod r).Sol v x ↔
    (p.prod (q.prod r)).Sol (fun a => v ((a.1,a.2.1),a.2.2)) (fun a => x ((a.1,a.2.1),a.2.2)) := by
  simp only [sol_prod]
  let e := zip q.K Y r.K Z
  refine Iff.trans ?_ e.forall_congr_left.symm
  rw [Prod.forall, forall_comm]

  refine forall_congr' fun i => forall_congr' fun j => ?_
  apply eq_iff_iff.mp
  congr 1
  · funext a
    symm
    change ((q.gen.mat ⊗ₖ r.gen.mat) *ᵥ (fun b => v ((a,b.1),b.2))) (e (e.symm (i,j))) = _
    rw [e.apply_symm_apply, kron_mulVec]
    rfl
  · cases i <;> cases j <;> rfl

theorem sol_prod_gen_right [Fintype X] [Fintype Y]
    (p : PP X) (g : Gen Y)
    (v : p.portLayout.port × g.portLayout.port → ℂ) (x : X × Y → ℂ) :
    (p.prod g.pp).Sol v x ↔
      ∀ y, p.Sol (fun a => (g.mat *ᵥ (fun b => v (a,b))) y) (fun i => x (i, y)) := by
  rw [sol_prod]
  constructor
  · exact fun h y => h (Sum.inr y)
  · rintro h (i|i)
    · cases i
    · exact h i

theorem sol_prod_wire_right [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PP X) (s : ℝ)
    (v : p.portLayout.port × Y → ℂ) (x : X × Y → ℂ) :
    (p.prod (wire s Y)).Sol v x ↔
      ∀ y, p.Sol (fun a => v (a,y)) (fun i => x (i, y)) := by
  unfold wire
  rw [sol_prod_gen_right]
  simp_rw [Gen.wire_mat, one_mulVec]

theorem sol_prod_gens [Fintype X] [Fintype Y]
    (f : Gen X) (g : Gen Y)
    (v : f.portLayout.port × g.portLayout.port → ℂ) (x : X × Y → ℂ) :
    (f.pp.prod g.pp).Sol v x ↔ (f.prod g).mat *ᵥ v = x := by
  rw [sol_prod_gen_right]
  have h {v x} : f.pp.Sol v x ↔ f.mat *ᵥ v = x := by
    simp only [Sol, funext_iff]
    exact ⟨fun h i => h (Sum.inr i), fun h => by
        rintro (i|i)
        · cases i
        · exact h i⟩
  simp_rw [h, funext_iff]
  rw [Prod.forall, forall_comm]
  exact forall_congr' fun i => forall_congr' fun j =>
    Eq.congr_left (kron_mulVec ..).symm
