module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub

/-!
# Tensor-construction compatibility for mixed Hodge structures

Closure for `IsMHS`, and similarly for the weaker `Exhausts`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable (n : Type) [DecidableEq n] [Fintype n]

omit [DecidableEq n] [Fintype n] in
lemma conjSub_stepF (a p : ℤ) :
    conjSub (stepF (n → ℂ) a p) = stepF _ a p := by
  rw [stepF]
  split <;> simp

namespace MHS

/-- The pure structure of type `(a, a)`. -/
@[simps]
def step (a : ℤ) : MHS n where
  W := stepW _ (a+a)
  F := stepF _ a
  defined_W w := by
    rw [stepW]
    split
    · exact definedOver_sub_top
    · exact definedOver_sub_bot
  opposed := by
    simp only [conjSub_stepF]
    exact isOpposed_step ..

lemma step_piece (a i) :
    (step n a).piece i = if i = (a,a) then ⊤ else ⊥ := by
  simp only [piece, step, conjSub_stepF, delignePiece_step]

lemma step_action (a t) :
    ((step n a).action t).val = hodgeChar (a,a) t • 1 := by
  refine ext_iff_mulVec.mpr fun x => ?_
  rw [smul_mulVec, one_mulVec]
  exact (step n a).action_mulVec t (by rw [step_piece, ite_eq_left rfl]; trivial)


/-- Tensor unit. -/
def unit : MHS Unit := step Unit 0

lemma unit_action (t) : unit.action t = 1 := by
  refine Units.ext ((step_action Unit 0 t).trans ?_)
  simp [hodgeChar_apply]

lemma unit_sys : unit.sys = RSys.unit ⊤ HT :=
  RSys.ext rfl (funext unit_action)

variable {n} (M : MHS n)

/-- Evaluate a tensor expression. -/
def eval (e : TensorExpr) : MHS (e.idx n) :=
  TensorExpr.rec (motive := fun e => MHS (e.idx n)) M unit (fun _ _ => sum)
    (fun _ _ => tens) (fun _ => dual) e

lemma eval_x : M.eval .x = M := rfl
lemma eval_one : M.eval .one = unit := rfl
lemma eval_plus (e f : TensorExpr) : M.eval (e.plus f) = (M.eval e).sum (M.eval f) := rfl
lemma eval_tens (e f : TensorExpr) : M.eval (e.tens f) = (M.eval e).tens (M.eval f) := rfl
lemma eval_dual (e : TensorExpr) : M.eval e.dual = (M.eval e).dual := rfl

lemma eval_action (e : TensorExpr) (t) :
    (M.eval e).action t = e.eval (M.action t) := by
  induction e with
  | x => rfl
  | one => exact unit_action t
  | plus _ _ ih jh => rw [eval_plus, sum_action, ih, jh]; rfl
  | tens _ _ ih jh => rw [eval_tens, tens_action, ih, jh]; rfl
  | dual _ ih => rw [eval_dual, dual_action, ih]; rfl


lemma eval_sys (e : TensorExpr) : (M.eval e).sys = M.sys.eval e :=
  RSys.ext (map_one e.eval).symm (funext (M.eval_action e))

end MHS

namespace RSys

variable {n} {m : Type} [DecidableEq m] [Fintype m]
variable {K : IntermediateField ℚ ℂ} {I : Type*} {X : RSys K I n} {Y : RSys K I m} {h : HT → I}

lemma HasMHS.step (a : ℤ)
    (ha : ∀ t, (X.T (h t)).val = hodgeChar (a,a) t • 1) :
    X.HasMHS h (MHS.step n a) where
  act t := Units.ext ((ha t).trans (MHS.step_action n a t).symm)
  defined p := by
    rw [MHS.step_F, stepF, dRSub_eq_glSub]
    split
    · rw [map_top]; exact definedOver_sub_top
    · rw [map_bot]; exact definedOver_sub_bot

lemma isMHS_of_hodgePiece_eq_top {a : ℤ} (ha : X.hodgePiece h (a,a) = ⊤) :
    X.IsMHS h := by
  refine (HasMHS.step a fun t => ext_iff_mulVec.mpr fun x => ?_).isMHS
  rw [smul_mulVec, one_mulVec]
  exact mem_hodgePiece.mp (by rw [ha]; trivial) t

variable (K h) in
lemma unit_hasMHS : (unit K I).HasMHS h MHS.unit :=
  HasMHS.step 0 fun _ => by simp [hodgeChar_apply]

lemma HasMHS.eval {M} (hx : X.HasMHS h M) (e : TensorExpr) :
    (X.eval e).HasMHS h (M.eval e) := by
  induction e with
  | x => exact hx
  | one => exact unit_hasMHS K h
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual

lemma Exhausts.sum (hx : X.Exhausts h) (hy : Y.Exhausts h) : (X.sum Y).Exhausts h :=
  Groups.Exhausts.sum hx hy

variable (K h)

lemma unit_isMHS : (unit K I).IsMHS h :=
  (unit_hasMHS K h).isMHS

theorem tensorClosed_isMHS :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.IsMHS h) where
  unit := unit_isMHS K h
  sum _ _ _ _ _ _ _ _ := IsMHS.sum
  tens _ _ _ _ _ _ _ _ := IsMHS.tens
  dual _ _ _ _ := IsMHS.dual
  subquotient _ _ _ _ _ _ _ _ := IsMHS.subquotient

theorem tensorClosed_exhausts :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.Exhausts h) where
  unit := (unit_isMHS K h).exhausts
  sum _ _ _ _ _ _ _ _ := Exhausts.sum
  tens _ _ _ _ _ _ _ _ := Exhausts.tens
  dual _ _ _ _ := Exhausts.dual
  subquotient _ _ _ _ _ _ _ _ := Exhausts.subquotient

variable {K h}

lemma IsMHS.eval (hx : X.IsMHS h) (e : TensorExpr) : (X.eval e).IsMHS h :=
  (tensorClosed_isMHS K h).eval hx e

lemma IsMHS.generatedBy (hy : Y.IsMHS h) (hg : X.GeneratedBy Y) : X.IsMHS h :=
  (tensorClosed_isMHS K h).generatedBy hy hg

end RSys
end OAI.NumberTheory.Transcendence.Groups
