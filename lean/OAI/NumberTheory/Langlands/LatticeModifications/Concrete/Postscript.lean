module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarrierFormula

/-!
# Readouts of Minting certificates

A single list of conclusions for reference in the interpretation of
the compact charge prescription and wall identity. This is an auxiliary bundle, not a final target.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall Mint AG Counter Battalion
open scoped AG.Concrete

universe u

structure Readouts (R : Roster) : Prop where
  carry : CarryAPI R.toGround
  order : OrderAPI.{u} R
  projection : Node.ProjectAPI R.k
  chamber : MarketAPI.{u} R
  wall : TwinAPI.{u} R
  refresh {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
      {T : Node.Tower R.k A} {C : City.{u} S σ T} [C.Flourishes]
      (t : T.Warm) (i : C.Site) :
    ∃ b d : C.Site, ∃ (f : C.Road i b) (g : C.Road b d), ∀ (j : ℕ) α,
      (∃ y, EO.charge y = EO.part j (f.step.pull α)) ∧
      ∀ s, i.w.Voucher s j α →
        ∀ y, EO.charge y = EO.part j (f.step.pull α) →
          d.w.Matches (g.script (f.script s)) j (g.step.kPull y)
  consistent {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
      {T : Node.Tower R.k A} {C : City.{u} S σ T} [C.Wealthy] {i : C.Site}
      {s t j x} (m : i.Entries s j x) (n : i.Entries t j x) :
    ∃ b, ∃ f : C.Road i b, b.Q.desk.Agree (f.script s) (f.script t)
  local_formula {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
      {T : Node.Tower R.k A} {C : City.{u} S σ T} [C.Wealthy] {i : C.Site}
      {s j x d p} (m : i.Entries s j x) (n : i.w.Entry x j d p) :
    ∃ b, ∃ f : C.Road i b, b.Q.desk.Formula (f.script s) [f.depth d] (f.poly p)
  syntax_check {S : Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
      {X : Node R.k} {w : Window X Q} {s : Q.desk.Script} {j : ℕ} {α : X.E}
      (v : w.Voucher s j α) (healthy : Q.Healthy) :
    (∀ d p, (d,p) ∈ s → MvPolynomial.IsHomogeneous p j) ∧
    ∀ y : Q.X.Pt, ∃ d p, (d,p) ∈ s ∧ y ∈ Q.extent d

theorem readouts (R : Roster) : Readouts.{u} R where
  carry := carryAPI _
  order := orderAPI _
  projection := projectAPI _
  chamber := marketAPI _
  wall := twinAPI _
  refresh t i := by
    have := projectAPI R.toGround
    obtain ⟨b,f,p⟩ := i.fire t
    obtain ⟨d,g,q⟩ := b.fire t
    exact ⟨_,_,f,g,fun _ _ => ⟨p.lift ..,fun _ h _ => City.refresh p q h⟩⟩
  consistent {_ _ _ _ _ _ C} _ {_ _ _ _ _} m n :=
    letI := detects C
    (City.consistent m n).some
  local_formula {_ _ _ _ _ _ C} _ {_ _ _ _ _ _} m n :=
    letI := detects C
    (City.carrier m n).some
  syntax_check v h := ⟨fun _ _ => v.homogeneous,v.covers h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
