module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.TransposeQ
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.PbLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Still

/-! Constant symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune

open Analysis.Langlands

variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
open Deco
variable (d : Deco (e.al R))

lemma still (x) :
    x ∈ (e.deco d).Still ↔ t.pb d x ∈ d.Still := by
  rw [mem_Still,mem_Still,t.isSymbol]
  simp only [pi_inc]

def hold : (e.deco d).Still ≃ₗ[ℚ] d.Still where
  toFun p := ⟨_,(t.still d p.1).mp p.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun p := ⟨(t.pb d).symm p.1, by rw [t.still,LinearEquiv.apply_symm_apply]; exact p.2⟩
  left_inv _ := Subtype.ext ((t.pb d).symm_apply_apply _)
  right_inv _ := Subtype.ext ((t.pb d).apply_symm_apply _)

def held : Square ℚ (e.deco d).Still ≃ₗ[ℚ] Square ℚ d.Still :=
  squareEquiv (t.hold d)

lemma held_sq (x) :
    t.held d (Square.sq ℚ x) = Square.sq ℚ (t.hold d x) :=
  Square.map_sq (t.hold d).toLinearMap _

lemma liftOf (x a) :
    Phi.LiftOf (e.deco d).Still.subtype x a ↔
      Phi.LiftOf d.Still.subtype (t.held d x) (pbTropic e d a) := by
  constructor
  · intro h
    induction h with
    | sq h => rw [held_sq]; exact .sq ((t.pbLift ..).mp h)
    | principal h => rw [map_zero]; exact .principal ((pbPrincipal ..).mp h)
    | add _ _ p q => rw [map_add,map_add]; exact .add p q
    | smul _ _ p => rw [map_smul,map_smul]; exact .smul _ p
  · suffices ∀ y b, Phi.LiftOf d.Still.subtype y b →
        Phi.LiftOf (e.deco d).Still.subtype ((t.held d).symm y) ((pbTropic e d).symm b) by
      simpa only [LinearEquiv.symm_apply_apply] using this (t.held d x) (pbTropic e d a)
    intro y b h
    induction h with
    | @sq p _ h =>
      obtain ⟨q,rfl⟩ := (t.hold d).surjective p
      rw [← held_sq,LinearEquiv.symm_apply_apply]
      apply Phi.LiftOf.sq
      rw [t.pbLift, LinearEquiv.apply_symm_apply]
      exact h
    | principal h =>
      rw [map_zero]
      apply Phi.LiftOf.principal
      rwa [pbPrincipal e d,LinearEquiv.apply_symm_apply]
    | add _ _ p q => rw [map_add,map_add]; exact .add p q
    | smul _ _ p => rw [map_smul,map_smul]; exact .smul _ p

lemma symbol_still (p) :
    t.symbol d ((e.deco d).stillSym p) = d.stillSym (t.hold d p) :=
  Symbol.ext _ _ fun _ => t.pi_inc ..

lemma held_mul (x y) :
    t.held d (Square.mul ℚ x y) = Square.mul ℚ (t.hold d x) (t.hold d y) :=
  Square.map_mul (t.hold d).toLinearMap _ _

variable [HaveOmega k] [HaveOmega l]

lemma forms_still (p) :
    t.forms d ((e.deco d).still p) = d.still (t.hold d p) := by
  rw [still_eq,still_eq,forms_symbol,symbol_still]

lemma square_mul (x y) :
    t.square d (Square.mul ℝ x y) = Square.mul ℝ (t.forms d x) (t.forms d y) :=
  Square.map_mul (t.forms d).toLinearMap _ _

lemma square_stillQ (x) :
    t.square d ((e.deco d).stillQ x) = d.stillQ (t.held d x) := by
  induction x using Square.induction_on with
  | zero => simp
  | add _ _ p q => simp only [map_add,p,q]
  | mul => rw [held_mul,stillQ_mul,stillQ_mul,square_mul,forms_still,forms_still]

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
