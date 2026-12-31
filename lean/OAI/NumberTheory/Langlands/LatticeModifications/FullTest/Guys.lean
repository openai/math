module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint

/-! # Guy-lines for matching evaluations on common packets -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)
variable (π : (I → Tokens) → Prop)

/-- Same literal sheet in both testers. -/
structure Joint where
  sheet : Sheet P.M.N Idle
  domestic : P.bill.edict.program.ok sheet
  official : (stock P π).OK sheet

namespace Joint

variable {P π} (p : Joint P π)

abbrev left : (small P).test.Packet := ⟨p.sheet,p.domestic⟩

abbrev right : (studio P π).test.Packet := ⟨p.sheet,p.official⟩

abbrev live (i) := P.live i p.left

end Joint

/-- Matching pencils through the given packet (allowing arrows into
these pencils). -/
def Guy (s : ℕ → ℕ) (p : Joint P π) :=
  ∃ c : Lab.Stencil P.F P.F, c.Covers P.F.cone ∧
    ∃ (l : (small P).test.Pencil (P.F.degrees s) c)
      (r : (studio P π).test.Pencil (P.F.degrees s) c)
      (w : ((small P).film l).Match ((studio P π).film r)),
      (studio P π).High r ∧
      ∃ t, ∃ (a : p.left ⟶ l.f.obj t) (b : p.right ⟶ r.f.obj t),
        IsIso ((small P).test.gen.map a) ∧ IsIso ((studio P π).test.gen.map b) ∧
        ∀ i, p.live i → ∃ h, (small P).roll.map i a ≫ (w.iso i t h).hom =
          (studio P π).roll.map i b


class GuysLaw : Prop where
  guy {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) {π}
    (a : (stock P π).Arsenal s) (q : Joint P π)
    (one : (small P).test.rank q.left = 1) : Guy P π s q

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
