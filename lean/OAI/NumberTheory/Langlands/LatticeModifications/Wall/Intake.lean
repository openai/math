module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.Refund
public import OAI.NumberTheory.Langlands.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Surface
public import OAI.NumberTheory.Langlands.Valve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Bank
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Receipts

/-! # Intake formula -/

/-! ## Takings: Takings on a mask

Evaluation distribution for a vertical divisor, when essentially (for
pulled masses) binary by a mask on a target space. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Minted

open AG Space _root_.CategoryTheory ECy GD

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  {d : ℕ} {θ : M.Current d} {μ : O.Tax}
  {C : M.Crop} (h : C.Minted d θ μ)
  {Y : Space R.k} {H : GD Y} {g : Y ⟶ O.sp}
  {f : M.special.space ⟶ Y}
  (stage : Cup.Stage O.spAct.gd H g)
  (dim : DimLE Y (O.fdim d))
  (proper : PQPProper f) (over : f ≫ g = M.special.map)
  {G : M.special.gd.Map H f} (cart : Cup.Cart G)
  {ls : List H.lineR} (hl : ls.length = d)
  (port : ∀ x ∈ ls, x ∈ Cup.port H)

variable [Cup.API R.k]
variable [ECyAPI R.k] [ChartDimAPI R.k]

include h stage dim proper over cart hl port

lemma collect (p : Set Y.Pt) (q : Set M.special.space.Pt)
    (s : Finset C.ι)
    (t : ∀ x, HasDim x (O.fdim d) → HasDim (ptMap f x) (O.fdim d) → (ptMap f x ∈ p ↔ x ∈ q))
    (hs : ∀ i x, ptMap M.spIncl x = (C.row i).center → (i ∈ s ↔ x ∈ q)) :
    ∑ i ∈ s, C.mass (ls.map (linePull G)) i =
      μ.cup.app H g ls (clip p (ECy.push f (M.deposit d θ))) / d.factorial := by
  rw [h.cost _ (by rw [List.length_map,hl]) s q hs,
    clip_push' stage.charted h.fertile.stage.charted proper dim h.fertile.spdim p q t,
    h.valid.laws.push stage dim h.fertile.stage.charted h.fertile.spdim proper G cart port,
    over]

lemma mapped_top {i x} (hx : ptMap M.spIncl x = (C.row i).center)
    (ht : HasDim x (O.fdim d))
    (ne : C.mass (ls.map (linePull G)) i ≠ 0) :
    HasDim (ptMap f x) (O.fdim d) := by
  classical
  by_contra hn
  apply ne
  rw [← Finset.sum_singleton (C.mass (ls.map (linePull G))) i, h.collect stage dim proper over cart hl port ∅ {x},
    clip_empty stage.charted dim,map_zero,zero_div]
  · intro y _ hy
    exact iff_of_false (Set.notMem_empty _) (by rintro (rfl : y = x); contradiction)
  intro j y hy
  rw [Finset.mem_singleton,Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact h.fertile.closed.pt.injective (hy.trans hx.symm)
  · rintro rfl
    exact (h.covers _ ht).unique hy hx

lemma takings (p : Set Y.Pt) (a : VDivR M.param) (n : ℝ)
    (binary : ∀ (t : M.param.Touch) x, ptMap M.spIncl x = t.center →
      HasDim (ptMap f x) (O.fdim d) →
        (ptMap f x ∈ p → t.eval a = n) ∧ (ptMap f x ∉ p → t.eval a = 0))
    (test : ℝ → ℝ) :
    ∑ i, (test ((C.row i).eval a) - test 0) * C.mass (ls.map (linePull G)) i =
      (test n - test 0) *
        (μ.cup.app H g ls (clip p (ECy.push f (M.deposit d θ))) / d.factorial) := by
  classical
  choose x hx ht using h.top
  rw [← h.collect stage dim proper over cart hl port p (ptMap f ⁻¹' p)
      ({i | ptMap f (x i) ∈ p}) (fun _ _ _ => Iff.rfl),
    Finset.mul_sum,Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases z : C.mass (ls.map (linePull G)) i = 0
    · rw [z,mul_zero,mul_zero,ite_self]
    have hbin := binary (C.row i) (x i) (hx i)
      (h.mapped_top stage dim proper over cart hl port (hx i) (ht i) z)
    split
    · rw [hbin.1 (by assumption)]
    · rw [hbin.2 (by assumption),sub_self,zero_mul]
  · intro i y hy
    rw [h.fertile.closed.pt.injective (hy.trans (hx i).symm)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]


end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Minted

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day
open AG Space

lemma replace_fees
    {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} {d} (day : M.Day d)
    {C : M.Crop} (hc : C.Honest) {a e : VDivR M.param} (p : M.Portion e a)
    {ι : Type*} (x : ι → EPicR M.special.gd) (y : ι → ℝ) (ls : List ι) (test : ℝ → ℝ) :
    ∑ i, (test ((C.row i).eval a) - test 0) *
        C.mass (ls.map (fun j => x j - y j • M.cl a)) i =
      ∑ i, (test ((C.row i).eval a) - test 0) *
        C.mass (ls.map (fun j => x j - y j • M.cl e)) i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : (C.row i).eval a = 0
  · rw [z,sub_self,zero_mul,zero_mul]
  rw [day.mass_same p hc z x y ls]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

end

/-! ## Tender: Tender across a farm map -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {O K : Layer S} {X : A.Cell K} {N : Farm O}
  (a : N.Map X.farm) {d} (day : N.Day d)
  {l : ℕ} {M : Model (.plain S l) A.T} {q : X.Over M}

lemma Farm.Map.fee_imprint {s : EStamp X.farm.gd} (h : s.Vertical X.farm.param) :
    a.transplant.fee h.imprint = (h.pull a.gdMap a.away).imprint :=
  (h.imprint_pull ..).symm

include day
lemma Farm.Map.fee_supp {s : EStamp X.farm.gd} (h : s.Vertical X.farm.param) :
    N.supp (a.transplant.fee h.imprint) =
      ptMap a.special.map ⁻¹' (s.pull X.farm.gdSp).supp := by
  rw [a.fee_imprint,day.supp_imprint,a.pull_stamp_sp,EStamp.pull_supp]

lemma Drape.wired (D : Drape M) (q : X.Over M) :
    N.supp (a.transplant.fee (D.face q)) =
      ptMap (a.special.map ≫ q.toBase.map) ⁻¹' D.stamp.supp := by
  erw [face,a.fee_supp day,D.total_sp, ← preimage_pt_comp]
  exact congrArg (ptMap a.special.map ⁻¹' ·) (EStamp.pull_supp q.toBase.gdMap (s := D.stamp))

namespace Drape.Handle

variable {D : Drape M} {v : Set (D.Q.twist K.reed q.le).space.Pt}
  (f : D.Handle q v)

lemma tender :
    N.Portion (a.transplant.fee (D.face q)) (a.transplant.fee f.fee) := by
  rw [face,fee,a.fee_imprint,a.fee_imprint]
  exact day.portion _ (f.part.pull _)

lemma tender_supp :
    N.supp (a.transplant.fee f.fee) =
      ptMap (a.special.map ≫ q.proj) ⁻¹' D.zone v := by
  rw [fee,a.fee_supp day,f.supp,preimage_pt_comp]

end Drape.Handle

namespace Cloak

variable {n : ℕ+} (C : Cloak M n)
  (ha : a.layer.e = 1)
include ha

lemma wire_total (q : X.Over M) :
    a.transplant.fee (C.face q) + a.transplant.fee (C.swap.face q) =
      (n : ℕ) • VDivR.scalar _ := by
  rw [Drape.face,Drape.face,a.fee_imprint,a.fee_imprint, ← EStamp.Vertical.imprint_mul]
  refine EStamp.Vertical.scalar_imprint _ _ ?_ day.good day.rows.some
  intro B x
  have e := a.param_eq x
  rw [ha,PNat.one_coe,pow_one] at e
  rw [EStamp.mul_ideal, ← e, ← q.param]
  exact C.mul _

lemma binary [ChartDimAPI R.k]
    {v} (f : C.Handle q v)
    (hm : M.lug.Surface) (hq : C.Q.Surface)
    {D} (hd : DimLE M.lug.space D)
    {t : N.param.Touch} {x} (hx : ptMap N.spIncl x = t.center)
    (ht : HasDim (ptMap (a.special.map ≫ q.toBase.map) x) D) :
    (ptMap (a.special.map ≫ q.proj) x ∈ C.zone v →
      t.eval (a.transplant.fee f.fee) = (n : ℕ)) ∧
    (ptMap (a.special.map ≫ q.proj) x ∉ C.zone v →
      t.eval (a.transplant.fee f.fee) = 0) := by
  rw [← Set.mem_preimage, ← f.tender_supp a day]
  have portion := f.tender a day
  refine ⟨fun h => ?_,day.eval_miss hx.symm portion.eff⟩
  have hg : x ∈ N.supp (a.transplant.fee (C.face q)) := by
    rw [Drape.Handle.fee,a.fee_supp day] at h
    rw [Drape.face,a.fee_supp day]
    exact (f.part.pull _).subset h
  rw [C.wired a day] at hg
  have hb : x ∉ N.supp (a.transplant.fee (C.swap.face q)) := by
    rw [C.swap.wired a day]
    exact C.separate hm hq hd ht hg
  have eff : (a.transplant.fee (C.swap.face q)).Eff := by
    rw [Drape.face,a.fee_imprint]
    exact EStamp.Vertical.imprint_eff _
  rw [day.eval_hit portion hx.symm h, ← add_zero (t.eval _), ← day.eval_miss hx.symm eff hb,
    ← map_add,C.wire_total a day ha,map_nsmul,t.eval_scalar,nsmul_eq_mul,mul_one]

end Cloak

omit day

namespace Ordnance.Cell.Over

variable (q)

include a q in
lemma high : l ≤ O.level := q.le.trans (by exact_mod_cast a.layer.le)

noncomputable abbrev relayLayer := a.layer.trans q.map.layer

noncomputable abbrev relay : Special.Map (q.relayLayer a) N.special M.special :=
  a.special.trans q.toBase

noncomputable def aft : N.special.space ⟶ (M.lug.twist O.reed (q.high a)).space :=
  pb.lift (q.relay a).map N.special.map (q.relay a).base

lemma aft_eqv :
    N.special.act.Equivariant (M.lug.twist O.reed (q.high a)).act (q.aft a) :=
  M.lug.equivariant_twist _ (q.relay a).equivariant N.special.equivariant

lemma aft_swivel :
    q.aft a ≫ M.lug.swivel a.layer.reed (q.high a) q.le = a.special.map ≫ q.proj := by
  apply (M.lug.twist_pullback q.le).hom_ext
  · rfl
  · exact a.special.over.symm

lemma aft_zone (D : Drape M) (v) :
    ptMap (q.aft a) ⁻¹' D.zone (ptMap (D.Q.swivel a.layer.reed (q.high a) q.le) ⁻¹' v) =
      ptMap (a.special.map ≫ q.proj) ⁻¹' D.zone v := by
  rw [D.zone_pull,preimage_pt_comp,aft_swivel]

end Ordnance.Cell.Over
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! ## Hold: Filling the hold

Geometry of the equivariant transfer from a farm to the product jet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory GD ECy

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
  {S : Shape R} {A : Ordnance S} {O K : Layer S}
  {l : ℕ} {M : Model (.plain S l) A.T} {P : Payload R.k}
  (B : Fuselage S l P)

omit [ChowBM R.k] [Biv (Space R.k)] in
lemma Reframe.Equivariant.arr_comp
    {X Y Z : Space R.k} {l m n : ℕ∞}
    {x : X ⟶ S.inputs} {y : Y ⟶ S.inputs} {z : Z ⟶ S.inputs}
    {G : Reframe l x} {H : Reframe m y} {I : Reframe n z}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (ha : G.Equivariant H a) (hb : H.Equivariant I b) (hc : G.Equivariant I c)
    (e : a ≫ b = c) :
    ha.map.arr ≫ hb.map.arr = hc.map.arr := by
  have E := (ha.trans hb).gd_congr hc e
  rw [ha.gd_trans] at E
  exact E
namespace Fuselage

variable {X : A.Cell K} {N : Farm O} (W : N.Skiff P)
  (a : N.Map X.farm) (q : X.Over M)

abbrev gap : N.special.space ⟶ B.jet M.lug (r := O.reed) (q.high a) :=
  prod.lift (q.aft a) (N.spIncl ≫ W.view)

lemma gap_over : B.gap W a q ≫ B.tail M.lug (q.high a) = N.special.map := rfl

structure Load where
  G : N.special.gd.Map (B.jetG M.lug (q.high a)) (B.gap W a q)
  eqn : G.arr ≫ (B.jetAct M.lug (q.high a)).map.arr = (q.aft_eqv a).map.arr

namespace Load
variable {B W a q} (g : B.Load W a q)

lemma cart : Cup.Cart g.G :=
  (Cup.Cart.action _).cancel_arr ((q.aft_eqv a).cart_of_level rfl) g.eqn

abbrev carry : (B.planeG M.lug).lineR →ₗ[ℝ] N.special.gd.lineR :=
  (linePull g.G).comp (linePull (B.downMap M.lug (q.high a)))

lemma carry_fst (x) :
    g.carry (linePull (B.planeAct M.lug).map x) = linePull (q.relay a).gdMap x := by
  have eq :
      g.G.arr ≫ (B.downMap M.lug (q.high a)).arr ≫ (B.planeAct M.lug).map.arr =
        (q.relay a).gdMap.arr := by
    change _ ≫ (B.jetAct M.lug (q.high a)).map.arr ≫
      (M.lug.twist_equivariant (r := O.reed) (q.high a)).map.arr = _
    rw [← Category.assoc,g.eqn]
    exact (q.aft_eqv a).arr_comp _ (q.relay a).equivariant rfl
  rw [carry,LinearMap.comp_apply, ← linePull_trans, ← linePull_trans]
  exact LinearMap.congr_fun (linePull_eq_of_arr _ _ eq) _

end Load

lemma runway : (prod.fst ≫ M.special.map : B.plane M.lug ⟶ _) ≫ (Layer.plain S l).spBase =
    B.vector M.lug := rfl

variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] [SlipstreamAPI R]

lemma forward {θ} (w : W.Valid) (hm : M.Valid) (hl : 0 < l)
    (hd : DimLE M.lug.space B.altitude)
    (hp : ECy.push M.map θ = (Layer.plain S l).streamWater)
    (over : a.map ≫ X.M.map = W.base ≫ a.layer.map)
    (unit : a.layer.e = 1)
    {β : Op (S.forget (q.relayLayer a).le)}
    (rise : S.RiseOp (q.relayLayer a).le β) :
    PQPProper (B.gap W a q) ∧
    DimLE (B.plane M.lug) B.trimDim ∧
    DimLE (B.jet M.lug (r := O.reed) (q.high a)) (O.fdim B.loadDim) ∧
    ECy.push (B.gap W a q) (N.deposit B.loadDim W.current) =
      B.jetCap M.lug (q.relayLayer a) β (q.high a) B.runway (M.farm.deposit S.dim θ) := by
  exact w.transfer hm hl hd hp (q.relayLayer a)
    (show a.layer.e * q.map.layer.e = 1 by rw [unit,q.unit,mul_one]) rise
    (a.map ≫ q.map.map)
    (by erw [Category.assoc,q.map.over, ← Category.assoc,over]; rfl)
    (prod.isPullback _ _) (B.tarmac _ _ _ B.runway) _ (B.gap_over W a q)
    (a.trans q.phi).comm rfl

lemma gap_top [ChartDimAPI R.k]
    (p : P.Valid) (m : M.lug.Surface)
    (hd : DimLE M.lug.space B.altitude) (dp : DimLE (B.plane M.lug) B.trimDim)
    (up : (q.relayLayer a).Rises)
    {x} (ht : HasDim (ptMap (B.gap W a q) x) (O.fdim B.loadDim)) :
    HasDim (ptMap (a.special.map ≫ q.toBase.map) x) B.altitude := by
  have hx := (up.room.base (B.tarmac M.lug _ _ B.runway)).top (B.plane_stage p m).charted
    dp (B.jetDiff O) ht
  have E := ((SlipstreamAPI.room p).base (prod.isPullback M.lug.space P.space).flip).top
    m.chart hd B.trimDiff hx
  rw [← ptMap_comp, ← ptMap_comp] at E
  exact E

end Fuselage
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! ## Intake: Intake formula for a pricing mask -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory GD ECy

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
  {S : Shape R} {A : Ordnance S} {O K : Layer S}
  {c : S.Center} {n : ℕ+} {L : c.Latch A.T n}
  {P : Payload R.k} {B : Fuselage S L.level P}
  {X : A.Cell K} {N : Farm O} {W : N.Skiff P}
  {a : N.Map X.farm} {q : X.Over L.M} (g : B.Load W a q)

omit [ChowBM R.k] [Biv (Space R.k)] in
lemma Farm.Map.cl_fee {M : Farm K} (k : N.Map M) (e) :
    N.cl (k.transplant.fee e) = EPicR.pull k.special.gdMap (M.cl e) := by
  change EPicR.pull _ (VDivR.cls (VDivR.pull _ _ e)) =
    EPicR.pull k.special.gdMap (EPicR.pull _ _)
  rw [VDivR.cls_pull, ← EPicR.pull_comp, ← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr k.comm.symm k.comm_arr.symm) _

namespace Fuselage.Load

lemma carry_head (x) :
    g.carry (linePull (B.planeAct L.M.lug).map x) =
      EPicR.pull a.special.gdMap (EPicR.pull q.toBase.gdMap x) := by
  rw [g.carry_fst,Ordnance.Cell.Over.relay,Special.Map.gd_trans]
  exact linePull_trans ..

set_option backward.isDefEq.respectTransparency.types false in
lemma carry_thread (w) :
    g.carry (linePull (B.planeAct L.M.lug).map (L.thread w)) = N.hrz w := by
  rw [g.carry_head,L.pull_thread,a.pull_hrz]
  exact L.high.trans (by exact_mod_cast q.le)

set_option backward.isDefEq.respectTransparency.types false in
lemma carry_tip :
    g.carry (linePull (B.planeAct L.M.lug).map L.tip) =
      - N.cl (a.transplant.fee (L.cloak.face q)) := by
  rw [g.carry_head,L.pull_tip,a.cl_fee,map_neg]

end Fuselage.Load

namespace Shape.Center.Latch

variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable
  [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [Brooke.Bay R] [LandAPI S]
  [SlipstreamAPI R] [RiseAPI R]
  [S.WeightLaw] [S.ChangeLaw] [S.RateAPI]

variable {v : Set (L.cloak.Q.twist K.reed q.le).space.Pt}
  (f : L.cloak.Handle q v)
  {r : Reading A.D O} {s : Reading A.D K} {U : Set A.D.Stone}
  (sel : L.Selects s q.le U v) (cU : IsClopen U)
  (over : a.map ≫ X.M.map = W.base ≫ a.layer.map)
  (unit : a.layer.e = 1) (reads : a.layer.Reads r s)
  (w : W.Valid) {d} (day : N.Day d)
  {ν} (bal : A.D.Balanced ν) {C : N.Crop}
  (mint : C.Minted B.loadDim W.current (r.rate ν))
  {θ} (hp : ECy.push L.M.map θ = (Layer.plain S L.level).streamWater)
  {y} (e : Stripe L.cloak.q (L.M.farm.deposit S.dim θ) y)

include sel cU over unit reads w day bal mint hp e

lemma intake {ls : List (B.planeG L.M.lug).lineR}
    (hl : ls.length = B.loadDim)
    (port : ∀ x ∈ ls, x ∈ Cup.port (B.planeG L.M.lug))
    (test : ℝ → ℝ) :
    ∑ i, (test ((C.row i).eval (a.transplant.fee f.fee)) - test 0) *
        C.mass (ls.map g.carry) i =
      (test (n : ℕ) - test 0) * ν.amount U * (earning B y ls / B.loadDim.factorial) := by
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  have : NeZero (Layer.plain S L.level).level := this
  have : NeZero O.level := ⟨Nat.ne_zero_of_lt w.high⟩
  let t := q.relayLayer a
  obtain ⟨pr,dp,dj,dep⟩ := B.forward W a q w L.pol.toValid L.pos e.dim hp over unit
    (RateAPI.rises t.le)
  let v' := ptMap (L.cloak.Q.swivel a.layer.reed (q.high a) q.le) ⁻¹' v
  have sel' : L.Selects r (q.high a) U v' :=
    sel.swivel _ a.layer.reed (fun _ d => reads _ d)
  have m := Model.surface L.pol.toValid
  let u := B.downMap L.M.lug (r := O.reed) (q.high a)
  have hb : ls.map g.carry = (ls.map (linePull u)).map (linePull g.G) := by
    rw [List.map_map]; rfl
  rw [hb]
  refine (mint.takings (B.jet_stage (r := O.reed) (q.high a)
     w.payload m w.layer.habit.chart_sp)
    dj pr (B.gap_over W a q) g.cart (ls := ls.map (linePull u)) (by rwa [List.length_map])
    ?_ (ptMap prod.fst ⁻¹' L.cloak.zone v') _ (n : ℕ) ?_ test).trans ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact Cup.port_pull (port _ hz) _
  · intro j x hx ht
    rw [Set.mem_preimage, ← ptMap_comp]
    rw [show B.gap W a q ≫ prod.fst = q.aft a from rfl, ← Set.mem_preimage,
      q.aft_zone a L.cloak.toDrape v]
    exact L.cloak.binary a day unit f m L.cloak.surface e.dim hx
      (B.gap_top W a q w.payload m e.dim dp (t.rises L.pol.layer w.layer L.pos) ht)
  · rw [dep,sel'.mask_revenue B cU w.payload w.layer bal t B.runway hl port e,
      mul_div_assoc,mul_assoc]

include g in
lemma take_home
    {ι : Type*} (source : ι → (B.planeG L.M.lug).lineR)
    (target : ι → N.special.gd.lineR) (z : ι → ℝ) (ls : List ι)
    (hl : ls.length = B.loadDim)
    (carry : ∀ j, g.carry (source j) = target j -
      z j • N.cl (a.transplant.fee (L.cloak.face q)))
    (port : ∀ j, source j ∈ Cup.port (B.planeG L.M.lug))
    (test : ℝ → ℝ) :
    ∑ i, (test ((C.row i).eval (a.transplant.fee f.fee)) - test 0) *
        C.mass (ls.map (fun j => target j - z j • N.cl (a.transplant.fee f.fee))) i =
      (test (n : ℕ) - test 0) * ν.amount U *
        (earning B y (ls.map source) / B.loadDim.factorial) := by
  rw [day.replace_fees mint.toHonest (f.tender a day),
    ← intake g f sel cU over unit reads w day bal mint hp e (by rwa [List.length_map])]
  · simp_rw [List.map_map,Function.comp_def,carry]
  · rintro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact port _

end Shape.Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
