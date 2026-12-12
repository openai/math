module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Window
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WireGrading

/-!
# Digit-band pairings

Two complex conventions. In either case labels in real/imag coords.
`Band.real S (I × Bool)`: negative-imaginary *wire coordinate*, unsigned pairing;
`Band.cplx`: imaginary wire coordinate, signed pairing.
Also general image count under transpose.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open Function LimitStates
open scoped Matrix

variable [Digit]

namespace PairedData

open scoped Alphabet in
-- As in Mathlib LinearMap.finrank_range_dualMap_eq_finrank_range,
-- here counting directly.
lemma tr_card_range (a b : PairedData) (f : a.W →+ b.W) :
    Nat.card (tr a b f).range = Nat.card f.range := by
  let d := ofW f.range
  let g := tr a d f.rangeRestrict
  let h := tr d b f.range.subtype
  have t : tr a b f = g.comp h := tr_comp a d b f.range.subtype f.rangeRestrict
  have hs : Surjective h := (surjective_tr ..).mpr Subtype.val_injective
  have gi : Injective g := (injective_tr ..).mpr f.rangeRestrict_surjective
  rw [t, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr hs, ← AddMonoidHom.range_eq_map]
  exact (Nat.card_congr (Equiv.ofInjective g gi)).symm.trans d.card

end PairedData

lemma size_push_top {ι : Type} {S : Scale ι} {C : LabelOperators S} {A B : Band S} (f : Hom A B) :
    C.size (push f ⊤) = S.span (fun i => (f i).range) := by
  rw [push, C.size_back_top]
  have h : (fun i => width (f.tr i).range) = fun i => width (f i).range :=
    funext fun i => congrArg (fun n : ℕ => Real.log n) (PairedData.tr_card_range ..)
  unfold Scale.span
  rw [h]

namespace PairedData

/-! ## Word pairing -/

def signAct (b : Bool) : QZ ≃+ QZ :=
  if b then AddEquiv.neg _ else .refl _

/-- Standard digit character, with optional negation of QZ on the output. -/
abbrev wordSigned (b : Bool) (K : Region) : PairedData :=
  perfect (W := Word K) (X := Word K)
    ((AddMonoidHom.compHom
      ((signAct b).toAddMonoidHom.comp (QZ.ofZMod _))).comp (AddMonoidHom.mul (R := Word K)))
    (by
      intro x y h
      have e : signAct b (QZ.ofZMod _ (x * 1)) = signAct b (QZ.ofZMod _ (y * 1)) :=
        DFunLike.congr_fun h 1
      simpa using (signAct b).injective e)
    rfl

lemma char_wordSigned (b : Bool) (K : Region) (x w : Word K) :
    (wordSigned b K).char x w = signAct b (QZ.ofZMod _ (x * w)) := rfl

abbrev word := wordSigned false

local notation "p" => Digit.val

lemma char_word (K : Region) (x w : Word K) :
    (word K).char x w = QZ.ofZMod _ (x * w) := rfl

variable {I J : Type}

abbrev serial (I : Type) [Finite I] (K : Region) : PairedData :=
  pi (fun _ : I => word K)

/-- Pairing real coordinates with plus sign, imag. with minus. -/
abbrev stereo (I : Type) [Finite I] (K : Region) : PairedData :=
  pi (fun j : I × Bool => wordSigned j.2 K)

section Matrix
variable (K : Region)

lemma char_stereo [Fintype I] (x w : CTag I K) :
    (stereo I K).char x w = QZ.ofZMod _
      ((fun i => x (i,false)) ⬝ᵥ (fun i => w (i,false))
       - (fun i => x (i,true)) ⬝ᵥ (fun i => w (i,true))) := by
  unfold stereo
  rw [char_pi, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
  simp only [dotProduct, map_sub, map_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  rfl

variable [Finite I] [Finite J]

lemma tr_cop (M : Matrix J I (Word K)) :
    tr (stereo I K) (stereo J K) (cop M) = cop Mᵀ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine (tr_eq_iff ..).mpr fun x w => ?_
  rw [char_stereo, char_stereo, cop, cop, op_apply, op_apply, ← mv_eq_mulVec, ← mv_eq_mulVec]
  simp only [mv_dbl]
  simp only [mv_eq_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma tr_copP (M : Matrix J I (PadicInt p)) :
    tr (stereo I K) (stereo J K) (copP K M) = copP K Mᵀ := by
  rw [copP_eq, copP_eq, tr_cop]; rfl

lemma tr_copZ (M : Matrix J I ℤ) :
    tr (stereo I K) (stereo J K) (copZ K M) = copZ K Mᵀ := by
  rw [copZ_eq, copZ_eq, tr_cop]; rfl

end Matrix

end PairedData

namespace Band

variable {ι : Type} (S : Scale ι)

abbrev spool (K : ι → Region) [S.Brief K] : Band S where
  duet i := PairedData.word (K i)
  narrowX := inferInstanceAs (S.Brief K)

variable (I : Type) [Finite I]

abbrev real (K : ι → Region) [S.Brief K] : Band S where
  duet i := PairedData.serial I (K i)
  narrowX := inferInstanceAs (S.Narrow (fun i => Columns I (K i)))

abbrev cplx (K : ι → Region) [S.Brief K] : Band S where
  duet i := PairedData.stereo I (K i)
  narrowX := inferInstanceAs (S.Narrow (fun i => CTag I (K i)))

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
