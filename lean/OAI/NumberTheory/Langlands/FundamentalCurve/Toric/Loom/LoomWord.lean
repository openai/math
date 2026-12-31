module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Key
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps

/-!
# Loom readings and recodings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Loom
variable (p : Loom)

def digitReel (x : p.Reel) : p.Vec := fun j => (x j).val
def digit (x : p.Word) : p.Vec := p.digitReel x.1

lemma digit_bound (x : p.Word) (j) : |(p.digit x j : ℝ)| ≤ p.s.u^1000000 := by
  unfold digit digitReel
  rw [Int.cast_natCast,abs_of_nonneg (by positivity),← p.long]
  exact_mod_cast (ZMod.val_lt _).le

def turn (a : p.s.posn) (x : p.Word) : p.Grid' := key (p.digit x) a

def mask (a : p.s.posn) (x : p.Word) : p.Grid' := x.2 * p.turn a x

lemma fair_mask (a : p.s.posn) : Fair (p.mask a) :=
  Fair.slice fun x => Fair.equiv (Equiv.mulRight (key (p.digitReel x) a))

lemma factors (a : p.s.posn) :
    ∃ v w : p.Grid' → p.Grid', p.turn a⁻¹ =
      fun x => v x.2 * w (p.mask (sameRow.rep a) x) := by
  obtain ⟨e,he⟩ := sameRow.rep_rel a
  refine ⟨e, fun z => (e z)⁻¹, ?_⟩
  funext x
  dsimp only
  rw [mask, map_mul, turn, turn, map_key, ← he, key_inv]
  rw [mul_inv,mul_inv_cancel_left]


def disp (v : p.Vec) (z : p.Pair) : p.Reel := fun j => ((skew z • v) j : ℤ)

lemma disp_swap (v : p.Vec) (z : p.Pair) : p.disp v z.swap = -p.disp v z := by
  have h : skew z.swap = -skew z := (neg_sub _ _).symm
  ext j
  simp [disp,h]

def ride (v : p.Vec) : Equiv.Perm (p.Word × p.Pair) where
  toFun x := ((x.1.1 + p.disp v x.2,x.1.2),x.2)
  invFun x := ((x.1.1 - p.disp v x.2,x.1.2),x.2)
  left_inv x := by simp
  right_inv x := by simp

lemma ride_add (v w : p.Vec) (x) :
    p.ride (v+w) x = p.ride v (p.ride w x) := by
  have h z : p.disp (v+w) z = p.disp v z + p.disp w z := by
    ext j
    simp [disp,mul_add]
  simp [ride,h,add_assoc]
  rw [add_comm (p.disp v _) _]

lemma ride_zero (x) : p.ride 0 x = x := by
  have h z : p.disp 0 z = 0 := by ext j; simp [disp]
  simp [ride,h]

lemma ride_neg (v : p.Vec) (x) : p.ride (-v) x = (p.ride v).symm x := by
  rw [← Equiv.apply_eq_iff_eq (p.ride v), ← ride_add,
    Equiv.apply_symm_apply,add_neg_cancel,ride_zero]


/-- Event where digit increment is as expected. -/
def clear (v : p.Vec) (x : p.Word × p.Pair) : Prop :=
  p.digit (p.ride v x).1 = p.digit x.1 + skew x.2 • v

variable {v : p.Vec} {x : p.Word × p.Pair}

def target (v : p.Vec) (a : p.s.posn) (z : p.Pair) : p.Grid' :=
  key v a ^ skew z

lemma turn_ride (a : p.s.posn) (h : p.clear v x) :
    p.turn a (p.ride v x).1 = p.turn a x.1 * p.target v a x.2 := by
  rw [turn,h,key_add,key_zsmul]
  rfl

lemma mask_ride (a : p.s.posn) (h : p.clear v x) :
    p.mask a (p.ride v x).1 = p.mask a x.1 * p.target v a x.2 := by
  rw [mask,p.turn_ride _ h,← mul_assoc]
  rfl

/-- Word modified on the error event, carrying the wrap correction on its pad. -/
def alter (v : p.Vec) (a : p.s.posn) (x : p.Word × p.Pair) : p.Word :=
  (x.1.1, x.1.2 * (p.turn a (p.ride v x).1 / (p.turn a x.1 * p.target v a x.2)))

lemma alter_clear (a : p.s.posn) (h : p.clear v x) :
    p.alter v a x = x.1 := by
  rw [alter,p.turn_ride _ h,div_self',mul_one]


lemma fair_alter (v : p.Vec) (a : p.s.posn) : Fair (p.alter v a) :=
  Fair.slice' fun z => Fair.equiv (Equiv.prodCongrRight fun x =>
    Equiv.mulRight (p.turn a (p.ride v ((x,1),z)).1 /
        (p.turn a (x,1) * p.target v a z)))

lemma residual (a : p.s.posn) :
    p.turn a (p.ride v x).1 * (p.target v a x.2)⁻¹ =
      p.turn a x.1 / x.1.2 * (p.alter v a x).2 := by
  dsimp only [alter]
  rw [← mul_assoc, div_mul_cancel, div_eq_mul_inv, mul_comm (p.turn a x.1) (_*_),
      mul_assoc,mul_inv_rev,inv_mul_cancel_right]

def Short (v : p.Vec) := ∀ j, |(v j : ℝ)| ≤ p.s.u

lemma skew_bound (z : p.Pair) : |(skew z:ℝ)| ≤ p.s.u := by
  apply le_trans _ p.room
  have h := z.1.isLt
  have k := z.2.isLt
  exact_mod_cast (show |skew z| ≤ (2^p.m : ℕ) by rw [skew,abs_le]; omega)

end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
