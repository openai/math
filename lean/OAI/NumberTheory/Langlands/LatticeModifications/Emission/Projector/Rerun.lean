module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake

/-!
# Slice-wise criterion under arbitrary target index recovery
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

set_option backward.isDefEq.respectTransparency.types false in
/-- Drop the condition that the yearwise target endpoints are literally
computed by the base of the branch. To issue a sale on a row of pulled
data, it suffices to supply rows of coarse-indexed sales matching an
actual yearwise sale where relevant. -/
theorem rerun {L : Type} {a d : Grain (fun _ : L => K)} {π : I → L} {σ : J → L}
    (h : σ = π ∘ b.base)
    (w : x.Arrow (rep π a) (rep π d))
    (p : y.Peg (rep σ a)) (leg : y.hedge.Legal (y.pure p))
    (n : y.Arrow (rep σ a) (rep σ d))
    (u : ∀ l j, (y.rod j).peg (a.atom l))
    (v : ∀ l j, (y.rod j).entry (a.atom l) (d.atom l))
    (hp : ∀ j, u (σ j) j = p j)
    (hn : ∀ j, v (σ j) j = n.shoot.val j)
    (hw : ∀ᶠ i in x.U.f, ∀ ok, (P.scope.foot i ok).Sail (a.atom (π i)) (d.atom (π i))
      (w.shoot.val i) (u (π i)) (v (π i))) :
    ∃ s : P.Sale w, HEq (show y.Arrow (rep σ a) (rep σ a) from ⟨_,leg⟩) s.den ∧ HEq n s.num := by
  subst σ
  refine ⟨⟨p,leg,n,?_⟩,.refl _,.refl _⟩
  filter_upwards [hw] with i wi ok
  apply (wi ok).congr <;> filter_upwards [b.back i] with j e <;> subst i
  · simpa using hp j
  · simpa [Shoot.val] using hn j

namespace Sale
variable {a d : Grain (fun _ : I => K)} {w : x.Arrow a d}

abbrev down (s : P.Sale w) :=
  b.slice (fun i j => (y.rod j).peg (a.atom i)) s.peg
abbrev up (s : P.Sale w) :=
  b.slice (fun i j => (y.rod j).entry (a.atom i) (d.atom i)) s.num.shoot.val

/-- A local condition that already includes goodness. -/
def Set (s : P.Sale w) (i : I) : Prop :=
  ∃ ok, (P.scope.foot i ok).Sail (a.atom i) (d.atom i)
    (w.shoot.val i) (s.down i) (s.up i)

theorem freq (s : P.Sale w) (h : P.scope.Whole) : ∀ᶠ i in x.U.f, s.Set i := by
  filter_upwards [s.sail,h] with i hi ok
  exact ⟨ok,hi ok⟩

end Sale
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
