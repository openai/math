module

public import OAI.NumberTheory.Langlands.Vent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Leg actions on spools
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}

@[expose] public section
namespace Spool

variable (X Y Z : L.Spool)

lemma encode_injective : Function.Injective (X.encode Y) :=
  Function.LeftInverse.injective (X.decode_encode Y)

lemma encode_aid : X.encode X (aid _) = aid _ := by simp [encode]

lemma encode_seq (f g) :
    X.encode Z (f ≫ₐ g) = X.encode Y f ≫ₐ Y.encode Z g := by
  simp [encode,Mor.seq_assoc]

def wind (z : L.Z) (f : Mor X.gen Y.gen) : Mor X.gen Y.gen :=
  X.decode Y ((L.D.translate false z).arrow (X.encode Y f))

lemma encode_wind (z f) :
    X.encode Y (X.wind Y z f) = (L.D.translate false z).arrow (X.encode Y f) :=
  X.encode_decode ..

lemma wind_seq (z f g) :
    X.wind Z z (f ≫ₐ g) = X.wind Y z f ≫ₐ Y.wind Z z g := by
  apply X.encode_injective Z
  rw [encode_wind,encode_seq X Y Z,encode_seq, encode_wind, encode_wind]
  exact (L.D.translate false z).arrow_seq ..

lemma wind_tensor (X' Y' : L.Spool) (z f g) :
    (X.tensor X').wind (Y.tensor Y') z (f ⊗ₐ g) = X.wind Y z f ⊗ₐ X'.wind Y' z g := by
  apply encode_injective
  erw [encode_wind, encode_tensor, encode_tensor, encode_wind, encode_wind]
  exact L.wireTensor_natural ..


variable [SecondCountableTopology T.K]

lemma send_wind (z f) :
    X.send Y (X.wind Y z f) = L.wires.tr z (X.send Y f) := by
  unfold send
  rw [encode_wind,L.tr_liftArrow]

variable [L.CoreScores]

lemma wind_aid (z) : X.wind X z (aid _) = aid _ := by
  apply send_injective
  rw [send_wind,send_aid]
  exact L.wires.score.tr_clear _ (L.wires.clear_aid _)

def gale (z : L.Z) : X.End →* X.End where
  toFun x := X.wind X z x
  map_one' := X.wind_aid z
  map_mul' _ _ := X.wind_seq X X z _ _

end Spool

variable [SecondCountableTopology T.K] [L.CoreScores]

def breeze {J : Type} (z : J → L.Z) : Vent L J where
  blow X := MonoidHom.pi (fun j => X.gale (z j))
  wr {X} Y x := by
    funext j
    change (X.tensor Y).wind (X.tensor Y) (z j) (x ⊗ₐ aid Y.gen) =
      X.wind X (z j) x ⊗ₐ aid Y.gen
    erw [Spool.wind_tensor,Spool.wind_aid]
  wl {Y} X y := by
    funext j
    change (X.tensor Y).wind (X.tensor Y) (z j) (aid X.gen ⊗ₐ y) =
      aid X.gen ⊗ₐ Y.wind Y (z j) y
    erw [Spool.wind_tensor,Spool.wind_aid]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
