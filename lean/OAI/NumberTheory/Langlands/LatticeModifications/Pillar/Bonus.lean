module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement

/-!
# Height caps

An input criterion for positive **signed** layer estimates, including
truncated cube estimates when no common ordinary base need be available.
Imposes receipt independence, vacancy of the fee insertion, and a height
cap on ordinary coupons, so signed coupon estimates at finite cost can
be run in length rather than residual cost.

The cap can depend on coupon price; can even vary through the station,
provided vacancy and receipt-independence errors are cheaper by that factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}

/-- Iterated scalar. -/
def snow {C : Ac} {X : C} (τ : Mor X X) : ℕ → Mor X X
  | 0 => aid _
  | n+1 => snow τ n ≫ₐ τ

variable (s : Station I) (p : Lamps M)

/-- Image of the nth power of the depth scalar. -/
def blanket (n : I → ℕ) : Plate p :=
  fun i A => (snow ((p i).τ.app ((p i).eval (M.V i A))) (n i)).range

def Scarce (n : I → ℕ) (m : I → Marker) (V : ∀ i, (p i).C) :=
  Tendsto (fun i => ((n i : ℝ)+1) * ((p i).ν (V i) / s.unit m i)) s.U.f (𝓝 0)

/-- Fee vacancy to the given precision. -/
def Light (n : I → ℕ) :=
  ∀ w A m, Mark s w A m → RoleSpare s.U A →
    ∀ r : ∀ i, Slip M i, Auth s A r →
      let f := fun i => (p i).eye.map ((r i).map (A i))
      Scarce s p n m (fun i => (f i).ker.obj) ∧
      Scarce s p n m (fun i => (f i).range.quot)

namespace Annual
variable {s p} {σ : Type} {O : Orchard σ} {H : Type} [AddCommGroup H]
variable (q : Annual s p O H)

/-- Signed coupon criterion at a given height. -/
structure Hat (h : H) (a : O.Fee) (n : I → ℕ) : Prop where
  light : Light s p n
  deep (A m) : q.Post h A m → RoleSpare s.U A →
    q.Goes A m (blanket p n) (q.plate h a)
  receipts (w A m) : Mark s w A m → RoleSpare s.U A → q.VQual h A →
    ∀ r t : ∀ i, Slip M i, Auth s A r → Auth s A t →
      let P := q.plate h a
      Scarce s p n m (fun i => (P.signed i (A i) (r i)).defect (P.signed i (A i) (t i)))

def Capped := ∀ h a, q.active h → O.Valid a → ∃ n, q.Hat h a n

end Annual
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
