module

public import OAI.NumberTheory.RankCircuits.Leaf.Piece

/-! Rounding a GL motion: three steps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack
open Ramp MatTrop
namespace Ice
set_option synthInstance.maxSize 4096
variable {E : EC.Env} {n : ℕˢ} {F G H : Shape}

abbrev Plane (E : EC.Env) := Marks E ×ᵢ Marks E

def turnStd {A : Type} [AddCommGroup A] (f : A → A) : Equiv.Perm (A × A) where
  toFun p := (f p.1 - p.2, p.1)
  invFun p := (p.2, f p.2 - p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

@[internal] def turn (H : Shape) : HPerm (Plane E) :=
  ★[f := opack (whirl (E:=E) H)](turnStd f)

/-- Approximately `(-H,-H⁻¹)` on tangent planes. -/
@[internal] def scroll (H : Shape) : HPerm (Plane E) :=
  turn H * turn H⁻¹ * turn H

@[internal] def swap (p : Plane E) : Plane E := ★(p.swap)
@[internal] def centerMark (H : Shape) (p : Plane E) := ifst (turn H p)

structure Path (H : Shape) (p q : Plane E) (z : Marks E) : Prop where
  eqz : z = dif (whirl H (ifst p)) (isnd p)
  eqw : isnd q = dif (whirl H⁻¹ z) (ifst p)
  eqt : ifst q = dif (whirl H (isnd q)) z

theorem path (H : Shape) (p : Plane E) :
    Path H p (scroll H p) (centerMark H p) := by
  constructor <;> standardize <;> rfl


@[internal] def bill (F G : Shape) (n : ℕˢ) (p p' : Plane E) :=
  cost F n (ifst p) (ifst p') + cost G n (isnd p) (isnd p')

variable {p q p' q' : Plane E} {z z' : Marks E}

theorem bill_swap :
    bill F G n (swap p) (swap p') = bill G F n p p' := by
  standardize; exact add_comm ..

@[scoped trop_trigger cost]
theorem cost_nn (F : Shape) (n : ℕˢ) (x y : Marks E) : 0 ≤ cost F n x y :=
  sq_nonneg _

theorem bill_self (F G : Shape) (n : ℕˢ) (p : Plane E) :
    bill F G n p p = 0 := by
  have s (F : Shape) (x : Marks E) : cost F n x x = 0 := by
    standardize
    rw [sub_self]
    simp [torLift,ZMod.valMinAbs_zero]
    rw [show (fun _ => 0) = (0 : Fin _ → ℝ) from rfl]
    simp [Grid.vnorm]
  simp [bill,s]

theorem Path.rev (P : Path H p q z) :
    Path H (swap q) (swap p) z := by
  obtain ⟨a,b,c⟩ := P
  constructor
  · standardize with c; rw [Prod.fst_swap,Prod.snd_swap,c,sub_sub_cancel]
  · standardize with b; rw [Prod.fst_swap,Prod.snd_swap,b,sub_sub_cancel]
  · standardize with a; rw [Prod.fst_swap,Prod.snd_swap,a,sub_sub_cancel]


theorem quad_neg (F H : Shape) (v : MVec) :
    massQuad F (-hmvec (hm H) v) = massQuad (F*H) v := by
  rw [massQuad,massQuad,mix_neg,hvnorm_neg,hm_mul,hmvec_mul]

private theorem move (f : NSA.Mild glacierS F) (g : NSA.Mild glacierS G)
    (h : NSA.Mild glacierS H)
    (P : Path H p q z) (P' : Path H p' q' z')
    (x : Interior (ifst p)) (mid : Interior z) (w : Interior (isnd q))
    (lo : glacierS.Mod (bill (F*H) (G*H⁻¹) n p p')) :
    bill F G n q q' =ₐ[glacierS.v] bill (F*H) (G*H⁻¹) n p p' := by
  let u := jump n (ifst p) (ifst p')
  let v := jump n (isnd p) (isnd p')
  unfold bill at *
  have du : Drift n (ifst p) (ifst p') u := drift_cost (f.mul h) (by trop)
  have dv : Drift n (isnd p) (isnd p') v := drift_cost (g.mul h.inv) (by trop)
  have dz : Drift n z z' (hmvec (hm H) u - v) := by
    rw [P.eqz,P'.eqz]
    exact (du.whirl x h).sub dv
  have dw : Drift n (isnd q) (isnd q') (-hmvec (hm H⁻¹) v) := by
    have d := (dz.whirl mid h.inv).sub du
    rwa [mix_sub,untangle,sub_right_comm,sub_self,zero_sub,← P.eqw,← P'.eqw] at d
  have dt : Drift n (ifst q) (ifst q') (-hmvec (hm H) u) := by
    have d := (dw.whirl w h).sub dz
    rwa [mix_neg,untangle',sub_eq_add_neg,neg_sub,← add_sub_assoc,
      neg_add_cancel,zero_sub,← P.eqt,← P'.eqt] at d
  have a := dt.cost_near f
  have b := dw.cost_near g
  rw [quad_neg] at a b
  change _ =ₐ[_] massQuad _ u + massQuad _ v
  trop

@[internal] def Good (H : Shape) (p : Plane E) :=
  Interior (ifst p) ∧ Interior (centerMark H p) ∧ Interior (isnd (scroll H p))

@[scoped trop_trigger bill] theorem bill_nn (F G : Shape) (n : ℕˢ) (p p' : Plane E) :
    0 ≤ bill F G n p p' := by unfold bill; trop

theorem transport (f : NSA.Mild glacierS F) (h : NSA.Mild glacierS H)
    (b : Good H p) {M} (m : glacierS.Mod M)
    (lo : min (bill (F*H) H⁻¹ n p p') (bill F 1 n (scroll H p) (scroll H p')) ≤ M) :
    bill F 1 n (scroll H p) (scroll H p') =ₐ[glacierS.v] bill (F*H) H⁻¹ n p p' := by
  obtain ⟨x,y,z⟩ := b
  rcases min_le_iff.mp lo with lo' | lo'
  · have a := move (n:=n) f (mild_one (by trop [dim])) h
      (path H p) (path H p') x y z
    rw [one_mul] at a
    exact a (by trop)
  · have z' : Interior (ifst (swap (scroll H p))) := by standardize with z; exact z
    have x' : Interior (isnd (swap p)) := by standardize with x; exact x
    have a := move (n:=n) h.inv (f.mul h) h (path H p).rev (path H p').rev z' y x'
    rw [inv_mul_cancel,mul_inv_cancel_right,bill_swap,bill_swap] at a
    trop [a (by trop)]

end Ice
end OAI.NumberTheory.RankCircuits.Leaf
