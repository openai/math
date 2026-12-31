module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LetterSalary
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TiedXi
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TiedLace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy

/-!
# Deck existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]

variable (r s : Reed A) [r.Valid] [s.Valid]

theorem duplex_ok (ne : r.y ≠ s.y) : (duplex r s c b).OK where
  normal_low := by
    rintro _ _ _ _ ⟨_,_,h⟩
    exact h.left.normal
  normal_high := by
    rintro _ _ _ _ ⟨_,_,h⟩
    exact h.right.normal
  draw p i d := by
    refine ⟨_,_,ne, ?_, r.trail_draw c Braced.valid p d, s.trail_draw c Braced.valid p.dual d⟩
    have h := r.kin_red s (native c.q p) (crumb_board (c := c) (b := b) Braced.valid d)
    rw [turn_inflate ne] at h
    exact h
  inf := by
    rintro _ _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩
    exact ⟨_,_,h.sup k⟩
  sup := by
    rintro _ _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩
    exact ⟨_,_,h.inf k⟩
  lace p _ _ h := Knot.lace b p h
  into m := by
    rintro _ _ _ ⟨_,_,h⟩
    exact ⟨_,_,h.into m⟩
  crop m := by
    rintro _ _ _ ⟨_,_,h⟩
    exact ⟨_,_,h.crop m⟩
  closed p i u hu a ha l := Knot.limit (r := r) (s := s) (c := c) (X := b.spark i)
    (p := p) (u := u) (G := board c) (a := a) ha hu l
  occ := by
    rintro _ _ _ _ ⟨_,_,h⟩
    exact h.dual_occ
  xi hp := by
    rintro _ _ _ ⟨_,_,h⟩
    exact h.xi hp (r.dual_regular s c ne _ hp)

theorem exists_loom [SocketAPI] [DiagonalAPI] : Nonempty (Loom c A b) := by
  have ex (y : Bool) : ∃ r : Reed A, r.y = y ∧ r.Valid := by
    obtain ⟨e,d,he,hd⟩ := DiagonalAPI.exists_diagonal T y
    exact ⟨⟨y,!y,by cases y <;> decide,e,d⟩, rfl, he,hd⟩
  obtain ⟨r,er,hr⟩ := ex false
  obtain ⟨s,es,hs⟩ := ex true
  have ne : r.y ≠ s.y := by rw [er,es]; decide
  obtain ⟨F,D,hF,hD,k⟩ := SocketAPI.duplex (c.seat_valid A)
    (Braced.valid (b := b)) c.basicEnergy (r.dual_regular s c ne)
    (r.duplex_ok (c := c) (b := b) s ne)
  let v : Side → Reed A
    | .low => r
    | .high => s
  have hv : ∀ z, (v z).Valid
    | .low => hr
    | .high => hs
  exact ⟨⟨v,hv,ne,F,D,hF,hD,k⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
