module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.RattleRoofGlaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fond
public import OAI.NumberTheory.Langlands.LatticeModifications.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cask

/-!
# Vertical voltage and block rates from the Burner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A}
  {F : FieldOver R.toGround} {t : unitBall F.K}
  {C : Scene S F} {D : Scene r.dst F}

lemma Ordnance.Active.pitched (h : A.Active C t) (ho : o.Valid) (z : r.Hot) :
    r.Pitched z.h h.q (o.peg z (F.coord t)) := by
  rw [← h.nudge_air]
  exact ho.pitched z (h.kindled ho _) h.coord_reg

lemma Ordnance.Active.rattle_open (h : A.Active C t) (ho : o.Valid) : r.Open C :=
  Shape.Rattle.open_of_pitched h.at_q (fun i a g => ⟨_,h.pitched ho ⟨i,a,g⟩⟩)

namespace Shape.Rattle

def Hot.lpf (z : r.Hot) : z.a.Mode := .left z.a.x.factor false
def Hot.rpf (z : r.Hot) : z.a.Mode := .right z.a.y.factor false

namespace Fuel

variable (f : Fuel o) (z : r.Hot)

def left := f.charge z z.lpf z.a.leftTax
def right := f.charge z z.rpf z.a.rightTax

def slot (w : S.Panel → ℝ) : VDivR f.M.param :=
  w (r.left z.h) • f.left z + w (r.right z.h) • f.right z

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
def blend : (S.Panel → ℝ) →ₗ[ℝ] VDivR f.M.param where
  toFun w := ∑ z, f.slot z w
  map_add' w v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold slot
    rw [Pi.add_apply,Pi.add_apply,add_smul,add_smul]
    exact add_add_add_comm ..
  map_smul' c w := by simp [slot,smul_add,smul_smul,Finset.smul_sum]

variable {f} {x : C.Framed} {y : D.Framed} {s : f.M.space F.ring}
variable (v : f.M.RattleVisit t x.pilot s) (ht : 0 < -Real.log ‖t‖) {a b : F.ring}

lemma charge_record (cleft : (f.coal z).Cleft s a b) (m : z.a.Mode) (tax : ℝ) :
    v.record ht (f.charge z m tax) =
      (-Real.log ‖m.dye (t ^ o.order z.i) a b‖) - (-Real.log ‖t ^ o.order z.i‖) * tax := by
  have knot : t ^ o.order z.i = a * b := v.param ▸ cleft.peg
  change (-Real.log ‖t‖) * VDivR.eval (F.valEnv ht) s (t := f.M.param) (v.ne ht) (f.charge z m tax) = _
  erw [charge,map_sub,map_smul,map_nsmul,
    VDivR.eval_scalar,VDivR.eval_of,cleft.eval_post,smul_eq_mul,nsmul_eq_mul,
    m.dye_eq knot]
  have eq : f.M.param.val s = (t : F.ring) := v.param
  change _ * ((-Real.log ‖a ^ _ * b ^ _‖) / _ -
    tax * (_ * ((-Real.log ‖(f.M.param.val s : F.ring)‖) / _))) = _
  rw [eq,norm_pow,Real.log_pow]
  change (-Real.log ‖t‖) * ((-Real.log ‖a ^ _ * b ^ _‖) / (-Real.log ‖t‖) -
    tax * (_ * ((-Real.log ‖t‖) / (-Real.log ‖t‖)))) = _
  rw [div_self ht.ne',mul_sub,mul_div_cancel₀ _ ht.ne']
  congr 1
  ring!

namespace Sound
variable (hf : f.Sound) {h : A.Active C t} (play : r.BridgePlay h x y)

include hf play v

lemma quotes (cleft : (f.coal z).Cleft s a b) :
    z.a.Quotes (z.sew x y) (C.tag (r.left z.h)) (C.tag (r.right z.h))
      (t ^ o.order z.i) a b := by
  obtain ⟨u,w,rfl,rfl,m,c⟩ := hf.glaze z s v.flexBase x.pilot.data v.data cleft
  have eq : core.proj R.p _ (o.peg z (F.coord t)) = (t ^ o.order z.i : F.ring) :=
    (map_pow (core.proj R.p _).hom _ _).trans
      (congrArg (· ^ o.order z.i) (F.proj_coord _))
  exact eq ▸ play.joins.quotes z.h h.at_q (h.pitched hf.valid z) m c

lemma blend_record (w) :
    v.record ht (f.blend w) = ∑ z : r.Hot, z.toll C (z.sew x y) w := by
  change v.record ht (∑ z, f.slot z w) = _
  erw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨a,b,c⟩ := (f.coal z).local_cleft s
  have q := hf.quotes z v play c
  unfold slot left right Hot.toll
  erw [map_add,map_smul,map_smul,charge_record _ v _ c,charge_record _ v _ c,
    q.leftOffset,q.rightOffset]
  rfl

lemma docket_left (e hi) :
    v.record ht (RealCoeff.of (f.docket z (.left e hi) (z.a.leftClear e hi)) : VDivR f.M.param) =
      -(z.sew x y).swap.rate z.a.y z.a.x
        (C.tag (r.right z.h)) (C.tag (r.left z.h)) e hi := by
  obtain ⟨a,b,c⟩ := (f.coal z).local_cleft s
  rw [← charge_nat,charge_record _ v _ c]
  exact ((hf.quotes z v play c).leftRate e hi).symm

lemma docket_right (e hi) :
    v.record ht (RealCoeff.of (f.docket z (.right e hi) (z.a.rightClear e hi)) : VDivR f.M.param) =
      (z.sew x y).rate z.a.x z.a.y
        (C.tag (r.left z.h)) (C.tag (r.right z.h)) e hi := by
  obtain ⟨a,b,c⟩ := (f.coal z).local_cleft s
  rw [← charge_nat,charge_record _ v _ c]
  exact ((hf.quotes z v play c).rightRate e hi).symm

end Sound

def cask (f : Fuel o) : r.Cask A where
  M := f.M
  stamp z := (f.coal z).u
  dye := f.blend

lemma quiet (f : Fuel o) {w} (h : r.Unheated w) : f.blend w = 0 := by
  refine Finset.sum_eq_zero (f := fun z => f.slot z w) (fun z _ => ?_)
  rw [slot,(h _ z.h).1,(h _ z.h).2,zero_smul,zero_smul,zero_add]

end Fuel
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
