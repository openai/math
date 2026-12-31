module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Desk

/-!
# Loss comparisons for raw cords

API for triangle inequalities, etc., without passing to a quotient on
the cuts or establishing a weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Filter

variable {I : Type} {d : Desk I} {X : Cord d}

namespace Cord

def Thrifty (X : Cord d) :=
  ∀ᶠ i in d.U.f, 0 < d.scale i * X.unit i

namespace Thrifty

lemma of_pos (k : d.Open) (p : X.Pos) : X.Thrifty :=
  (k.pos.and p).mono fun _ hi => mul_pos hi.1 hi.2

lemma of_weighs {r : ℝ} (k : d.Open) (p : X.Weighs r) : X.Thrifty :=
  of_pos k p.pos

lemma add (X : Cord d) (x y : I → ℝ) :
    d.price X.unit x + d.price X.unit y = d.price X.unit (x + y) := by
  simp only [Desk.price, Pi.add_apply, add_div, Bud.lot_add]

lemma zero (X : Cord d) : d.price X.unit 0 = 0 := by
  simp only [Desk.price, Pi.zero_apply, zero_div, Bud.lot_zero]

lemma delay_gc (P Q : X.Cut) (t : ℝ) :
    X.loss (X.delay t P) Q = X.loss P (X.peel t Q) :=
  congrArg (d.price _) (funext fun _ => Mor.gap_gc ..)

variable (k : X.Thrifty)
include k

lemma mono {x y : I → ℝ} (z : x ≤ᶠ[d.U.f] y) : d.price X.unit x ≤ d.price X.unit y :=
  Bud.lot_mono ((z.and k).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

lemma nonneg (P Q : X.Cut) : 0 ≤ X.loss P Q := by
  rw [← zero X]
  exact k.mono (.of_forall fun _ => gap_nonneg ..)

lemma tri (P Q R : X.Cut) : X.loss P R ≤ X.loss P Q + X.loss Q R := by
  unfold loss
  rw [add X]
  exact k.mono (.of_forall fun _ => gap_triangle ..)

lemma total (P Q R S : X.Cut) :
    X.loss (P ⊔ Q) (R ⊔ S) + X.loss (P ⊓ Q) (R ⊓ S) ≤ X.loss P R + X.loss Q S := by
  unfold loss
  rw [add X, add X]
  exact k.mono (.of_forall fun _ => gap_sup_add_gap_inf ..)

variable {P Q R S : X.Cut}

lemma of_le (z : X.loss P Q ≤ 0) : X.Below P Q :=
  z.antisymm (k.nonneg ..)

lemma below (z : ∀ᶠ i in d.U.f, P i ≤ Q i) : X.Below P Q := by
  apply k.of_le
  rw [← zero X]
  exact k.mono (z.mono fun _ hi => (gap_eq_zero.mpr hi).le)

lemma left (pq : X.Below P Q) (R : X.Cut) : X.loss P R ≤ X.loss Q R :=
  (k.tri ..).trans (le_of_eq (by rw [show X.loss P Q = 0 from pq,zero_add]))

lemma right (pq : X.Below P Q) (R : X.Cut) : X.loss R Q ≤ X.loss R P :=
  (k.tri ..).trans (le_of_eq (by rw [show X.loss P Q = 0 from pq,add_zero]))

lemma chain (pq : X.Below P Q) (qr : X.Below Q R) : X.Below P R :=
  k.of_le ((k.left pq R).trans_eq qr)

lemma refl (P : X.Cut) : X.Close P P :=
  have h : X.Below P P := k.below (.of_forall fun _ => le_rfl)
  ⟨h,h⟩

lemma congr (pq : X.Close P Q) (rs : X.Close R S) : X.loss P R = X.loss Q S :=
  le_antisymm
    ((k.left pq.1 _).trans (k.right rs.2 _))
    ((k.left pq.2 _).trans (k.right rs.1 _))

lemma sup_le (P Q R S : X.Cut) :
    X.loss (P ⊔ Q) (R ⊔ S) ≤ X.loss P R + X.loss Q S :=
  (le_add_of_nonneg_right (k.nonneg ..)).trans (k.total P Q R S)

lemma inf_le (P Q R S : X.Cut) :
    X.loss (P ⊓ Q) (R ⊓ S) ≤ X.loss P R + X.loss Q S :=
  (le_add_of_nonneg_left (k.nonneg ..)).trans (k.total P Q R S)

lemma sup (pq : X.Below P Q) (rs : X.Below R S) : X.Below (P ⊔ R) (Q ⊔ S) :=
  k.of_le ((k.sup_le P R Q S).trans (add_nonpos (le_of_eq pq) (le_of_eq rs)))

lemma inf (pq : X.Below P Q) (rs : X.Below R S) : X.Below (P ⊓ R) (Q ⊓ S) :=
  k.of_le ((k.inf_le P R Q S).trans (add_nonpos (le_of_eq pq) (le_of_eq rs)))

lemma sup_close (pq : X.Close P Q) (rs : X.Close R S) : X.Close (P ⊔ R) (Q ⊔ S) :=
  ⟨k.sup pq.1 rs.1,k.sup pq.2 rs.2⟩

lemma meet {J : Type*} (s : Finset J) (Q : J → X.Cut) (z : ∀ j ∈ s, X.Below P (Q j)) :
    X.Below P (s.inf Q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact k.below (.of_forall fun _ => le_top)
  | @insert j s hj ih =>
    rw [Finset.forall_mem_insert] at z
    rw [Finset.inf_insert]
    simpa only [inf_idem] using k.inf z.1 (ih z.2)

end Thrifty
end Cord
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
