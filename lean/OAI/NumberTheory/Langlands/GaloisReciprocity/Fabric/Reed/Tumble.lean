module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.BoardWire

/-!
# Fibrewise invariance of diagonal lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} {X : B.R.N}

open TimeGroup _root_.MeasureTheory

abbrev tumble (v : Bool → T.Z) (m : Motif T X) : Motif T X :=
  m.map id (fun x => T.act v x)

theorem extent_tumble (v : Bool → T.Z) (m : Motif T X) :
    (tumble v m).extent = m.extent := by
  unfold tumble
  induction m <;> simp_all

variable {c : Backdrop T} {v : Bool → T.Z}
  {G : (duo T).Sub} {m : Motif T X}

def Over (c : Backdrop T) (v : Bool → T.Z) : Prop :=
  ∀ i, map c.q.proj (v i) = 1

omit [Kit] [B.Valid] in
theorem over_here {w : T.Z} (hw : map c.q.proj w = 1) (j : Bool) :
    Over c (T.here j w) := by
  intro i
  obtain rfl|ne := eq_or_ne i j
  · rw [T.here_self,hw]
  · rw [T.here_ne ne,map_one]

omit [Kit] [B.Valid] in
theorem Over.scale (h : Over c v) (i : Bool) : scale (v i) = 1 := by
  rw [← scale_map c.q.proj, h, scale_one]

variable {A : T.Atlas} (r : Reed A)

def offset (v : Bool → T.Z) (z : T.Z) := (v r.y)⁻¹ * z * v r.x

theorem offset_eval (hv : Over c v) {p} (hp : Native c.q p) (z : T.Z) :
    p (r.offset v z) = p z := by
  obtain ⟨p,rfl⟩ := hp
  change p (map c.q.proj _) = p (map c.q.proj _)
  rw [offset,map_mul,map_mul,map_inv,hv,hv,inv_one,one_mul,mul_one]

theorem sight_trial_tumble (hv : Over c v) (hm : Permitted c.q G m) (z : T.Z) (d : ℝ) :
    r.sight (r.offset v z) d (tumble v m) =
      (r.diag (r.offset v z) d).trial m.encode (fun x => T.act v x) (fun p => p z) := by
  rw [WinRead.trial,Stencil.read_encode,sight,tumble,Stencil.eval_map]
  induction m with
  | red p x =>
      simp only [Stencil.eval,id_eq]
      rw [r.offset_eval hv hm.1]
  | join _ _ ih ik | meet _ _ ih ik => rw [Stencil.eval,ih hm.1,ik hm.2,Stencil.eval]

variable [House T]

theorem sight_tumble (hv : Over c v) (hm : Permitted c.q G m) (z : T.Z) (d : ℝ) :
    rk (r.sight (r.offset v z) d (tumble v m)) = rk (r.sight z d m) := by
  have h := r.diagLaws.val_act v z d m.encode (fun x => x) (fun p => p z)
  simp only [hv.scale,one_mul] at h
  rw [r.sight_trial_tumble hv hm,← trial_encode_self]
  exact h

theorem integral_offset (v : Bool → T.Z) (f : T.Z → ℝ) :
    ∫ z, f (r.offset v z) ∂kappa T.K = ∫ z, f z ∂kappa T.K :=
  (integral_mul_left_eq_self (fun z => f (z * v r.x)) (v r.y)⁻¹).trans
    (integral_mul_right_eq_self f (v r.x))

omit [House T] in
theorem tumble_here (hm : Permitted c.q (board c) m) {w : T.Z}
    (hw : map c.q.proj w = 1) (j : Bool) :
    tumble (T.here j w) m = m := by
  unfold tumble
  induction m with
  | red p x =>
      rw [Stencil.map,← T.actAt_eq,(mem_board c).mp hm.2 j w hw]
      rfl
  | join _ _ ih ik | meet _ _ ih ik => rw [Stencil.map,ih hm.1,ik hm.2]

theorem sight_fibre (hm : Permitted c.q (board c) m) {z z' : T.Z}
    (hz : map c.q.proj z = map c.q.proj z') (d : ℝ) :
    rk (r.sight z d m) = rk (r.sight z' d m) := by
  let w := z'⁻¹ * z
  have hw : map c.q.proj w = 1 := by rw [map_mul,map_inv,hz,inv_mul_cancel]
  have e := r.sight_tumble (over_here hw r.x) hm z' d
  rwa [tumble_here hm hw,offset,T.here_self,T.here_ne r.ne.symm,inv_one,one_mul,
    mul_inv_cancel_left] at e

variable [Loft A] [r.Valid]

theorem colen_tumble (hv : Over c v) (hm : Permitted c.q G m) :
    (r.pan (tumble v m)).colen = (r.pan m).colen := by
  rw [DL.rank (extent_tumble v m).le, DL.rank (s := m) le_rfl,
    ← r.integral_offset v (fun z => rk (r.sight z (m.extent z) (tumble v m)))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [r.offset_eval hv hm.extent,r.sight_tumble hv hm]

open Arith.Bundle.Panel in
theorem gap_tumble (hv : Over c v) {n : Motif T X}
    (hm : Permitted c.q G m) (hn : Permitted c.q G n) :
    gap (r.pan (tumble v m)) (r.pan (tumble v n)) = gap (r.pan m) (r.pan n) := by
  have h := r.colen_tumble hv (G := G) (m := m.meet n) ⟨hm,hn⟩
  change ((r.pan (tumble v m)) ⊓ r.pan (tumble v n)).colen = ((r.pan m) ⊓ r.pan n).colen at h
  have k := r.colen_tumble hv hm
  unfold colen at h k
  unfold gap
  linear_combination h - k

open Filter

theorem cost_act {p} {a : r.Pan X} (ha : r.Paired r c.q (board c) p a a)
    {w : T.Z} (hw : map c.q.proj w = 1) (j : Bool) (d : (duo T).pred X) :
    a.cost (r.M.cut (T.actAt j w d)) = a.cost (r.M.cut d) := by
  rw [T.actAt_eq, (r.L.bound_slot _ _).cost_eq ha.left,
    (r.L.bound_slot _ _).cost_eq ha.left]
  let m : Motif T X := .red p d
  let v := T.here j w
  change gap (r.pan (tumble v m)) a = gap (r.pan m) a
  obtain ⟨z,hz,h,_⟩ := ha.kin.approx
  have t (x : r.Pan X) := (continuous_gap.tendsto (x,a)).comp (tendsto_const_nhds.prodMk_nhds h)
  refine tendsto_nhds_unique_of_eventuallyEq (t _) (t _)
    (Eventually.of_forall fun n => ?_)
  have e := r.gap_tumble (m := m) (over_here hw j) ⟨ha.native,trivial⟩
    ((hz n).mono le_rfl le_top)
  rwa [tumble_here (hz n) hw] at e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
