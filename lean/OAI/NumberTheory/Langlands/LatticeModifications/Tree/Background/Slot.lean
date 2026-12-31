module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.ArithmeticGeometry.Langlands.Slot
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Unary-slot boxes at Canonical premises

Including tester evaluations corresponding to **any**
witnesses of authenticity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory DG UpperHalfPlane Probe Licence

section
variable {ι : Type}
variable (i : ι) {C : TriCat.{0}} (p : (ι → ℂ) → Price C)
    (S : Test ι) (M : Metal)
    (F : C ⥤ (S.Rep M.C).triCat)
    {T : Type} (t : T → S.Packet)

/-- The actual slot using packets for the tester evaluations of §87.
One may take all packets. -/
@[implicit_reducible]
def slot : Slot (fun x => (S.label (t x) i : ℝ)) where
  Act := C
  P z := p (fun _ => z)
  Coef := M.C.triCat
  Q := M.price
  Γ x := F ⋙ (S.atPacket M.C (t x)).h

end

/-- Anytime one has evaluation displaying prices at all parameters;
in particular for **any** evaluation from `Canonical` of the
licence of a D⁺, since the latter calls for these display premises
(in two pieces). -/
def SlotTheorem : Prop :=
  ∀ {ι : Type} [Fintype ι] [Subsingleton ι] (i : ι)
    {d : ι → ℕ}
    {S : Test ι} {M : Metal} {Q},
    Charter d S M Q →
    ∀ {C : TriCat.{0}} {p : (ι → ℂ) → Price C}
    {F : C ⥤ (S.Rep M.C).triCat},
    (∀ z ∈ upper, (p z).Display (Q z) F) →
    ∀ {T : Type} {t : T → S.Packet},
    (∀ x, ∃ j, S.rank (t j) = 1 ∧ S.label (t j) = x) →
    ∃ b, (slot i p S M F t).Boxes (d i) b

/-- Where the display premise comes from. Given witnesses as in
`Licence.Canonical`, actual tester evaluation displays the prices. -/
lemma evaluation_display
    {ι : Type} [Fintype ι]
    {S : Test ι} {G : Graph} {M : Metal} {Q} {a} {m}
    {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
    {s : Seal (base S G M Q a)} (hs : s.Spec m) {e : C ≅ s.S}
    (he : ∀ z, (p z.val).Display (s.price z) e.hom.h) :
    ∀ z ∈ upper, (p z).Display (Q z) (e.hom.h ⋙ s.test.h) :=
  fun _ h => (he ⟨_, h⟩).trans (hs.display _)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
