module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasOrientation
public import OAI.NumberTheory.Langlands.AG.BivTuple
public import OAI.NumberTheory.Langlands.AG.Orientation

/-! # Orientation of return-chamber products -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

def Roster.jetDimens (R : Roster) (m : ℕ) : ℕ :=
  ∑ _i : R.I, jetDim R.n R.E m

namespace Shape
variable {R : Roster} (S : Shape R)

lemma pb_lowerTrim {m m' : ℕ∞} (h : m ≤ m') :
    IsPullback (S.seat m') (S.lowerTrim h) (S.descendTrim h) (S.seat m) :=
  .of_bot (by rw [descendTrim_foot]; exact pb.isPullback _ _) rfl (pb.isPullback ..)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

open Classical in
/-- Auxiliary panel orientation: ordinary projective orientation,
then pull through perfection. -/
def auxOrientSlot (j : S.Aux) : Op (S.auxSlot j).toPt :=
  if h : BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j))) then
    (flatOp (toPt _)).thenAs h.op rfl
  else 0

lemma auxOrientSlot_eq (j : S.Aux)
    (h : BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j)))) :
    S.auxOrientSlot j = (flatOp (toPt _)).thenAs h.op rfl := by
  rw [auxOrientSlot,dite_eq_left h]
  rfl

def auxOrient : Op S.auxiliary.toPt :=
  Op.tuple S.auxOrientSlot

variable [JetOrientation R.p R.k R.n R.E]

def descendOrient {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    Op (S.descendTrim h) :=
  (Op.family (fun _ => returnLeg.orientLower _ _ _ h)).base (prod.map_fst_pb _ _)

def lowerTrimOrient {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    Op (S.lowerTrim h) :=
  (S.descendOrient h).base (S.pb_lowerTrim h)

variable [ChainOrientation R.p R.k R.n R.E]

def retOrient (m : ℕ) (i : R.I) :
    Op (returnLeg.base .. : S.ret m i ⟶ _) :=
  returnLeg.orient ..

def footOrient (m : ℕ) : Op (S.foot m) :=
  (S.auxOrient.base (prod.isPullback R.bases S.auxiliary).flip).thenAs
    ((Op.family (S.retOrient m)).base (prod.map_fst_pb _ _)) rfl

def trimOrient (m : ℕ) : Op (S.trim m).toPt :=
  (S.footOrient m).base (pb.isPullback (S.foot m) R.standard)

end Shape
open Shape

variable (R : Roster)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

class TrimOrientLaws : Prop where
  aux (S : Shape R) : BProper S.auxiliary.toPt
  foot (S : Shape R) (m : ℕ) :
    (S.footOrient m).Strong (-(S.dim : ℤ) - R.jetDimens m)
  descend (S : Shape R) {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    (S.descendOrient h).Strong (R.jetDimens m - R.jetDimens n : ℤ)
  compose (S : Shape R) {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    (S.footOrient m).thenAs (S.descendOrient h) (S.descendTrim_foot h) = S.footOrient n

namespace Shape
variable {R} [TrimOrientLaws R] (S : Shape R)

lemma strong_trimOrient (m : ℕ) :
    (S.trimOrient m).Strong (-(S.dim : ℤ) - R.jetDimens m) :=
  (TrimOrientLaws.foot _ _).base _

lemma strong_lowerTrimOrient {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    (S.lowerTrimOrient h).Strong (R.jetDimens m - R.jetDimens n : ℤ) :=
  (TrimOrientLaws.descend _ _).base _

lemma good_trim [Good (pt R.k)] (m : ℕ) : Good (S.trim m) :=
  (S.strong_trimOrient m).rep (.id_horiz _)

lemma trimOrient_comp {m n : ℕ} (h : (m : ℕ∞) ≤ n) :
    (S.trimOrient m).thenAs (S.lowerTrimOrient h) (show S.lowerTrim h ≫ _ =
      toPt (S.trim n) from rfl) = S.trimOrient n := by
  have b (t : ℕ∞) : IsPullback (S.seat t) (toPt _) (S.foot t) R.standard :=
    pb.isPullback _ _
  have e := Op.thenAs_base (S.footOrient m) (S.descendOrient h)
    (e := S.descendTrim_foot h) (TrimOrientLaws.foot S m).rep
    (TrimOrientLaws.descend S h).rep (b m) (S.pb_lowerTrim h) (r := toPt _) rfl (b n)
  rw [TrimOrientLaws.compose] at e
  exact e.symm

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
