module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.AG.RatFin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

/-! The full fitting action on badges is free. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

open _root_.CategoryTheory AG Space Shape _root_.OAI.NumberTheory.Langlands.Witt Profile

variable {R : Roster} {S : Shape R}

lemma freely {A : R.Alg} [PerfectRing A R.p] (b : Badge S A)
    {a a' : S.Actor ⊤ A} {h h'} (e : b.act a h = b.act a' h') :
    a = a' := by
  have v (i) : S.rationalClutch.changeActor h i =
      S.rationalClutch.changeActor h' i := by
    have w := congrArg (fun c => c.score i) e
    change (b.act ..).score i = (b.act ..).score i at w
    rw [score_act,score_act] at w
    exact Tags.Framed.act_injective (b.score i) Laurent.of_injective w
  have u : Changes.map (R.unjet A) a = Changes.map (R.unjet A) a' :=
    funext fun i => congrArg (fun x => (fun j => (x.edge j).val, x.close)) (v i)
  have w := congrArg (fun x => Changes.map (jetInv A) x) u
  change Changes.map ((jetInv A).comp (R.unjet A)) a =
    Changes.map ((jetInv A).comp (R.unjet A)) a' at w
  rw [jetInv_unjet] at w
  exact w

lemma starry {b c : Badge S (baseAlg R.k)} (e : b.data = c.data) :
    ∃ j : R.JAll, j • b = c := by
  have h (i) : R.ratF _ (c.g i * (b.g i)⁻¹) = c.g i * (b.g i)⁻¹ := by
    rw [map_mul,map_inv]
    symm
    nth_rw 1 [show c.g i = _ from c.mark i]
    nth_rw 1 [show b.g i = _ from b.mark i]
    rw [e]; group
  let j : R.JAll := fun i => J.mk _ (h i)
  refine ⟨j,Badge.ext e (funext fun i => ?_)⟩
  rw [smul_g,Ground.ratConst,MonoidHom.comp_apply,fromBase_baseAlg,Ground.ratMap_id]
  exact inv_mul_cancel_right _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

end

/-! Coset partition in a fibre of tickets. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RootPt

open AG Space MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {x y z : RootPt X (baseAlg R.k)}
  {j k : R.JAll}

def dest (x y : RootPt X (baseAlg R.k)) : Set R.JAll :=
  {j | ∃ a h, j • x = y.act a h}

lemma dest_memo (hj : j ∈ x.dest y) (e : y.badge = x.badge) :
    j ∈ x.badge.stabilizer := by
  obtain ⟨a,h,hj⟩ := hj
  exact ⟨a,h,(congrArg badge hj).trans (Badge.act_congr e rfl)⟩

lemma dest_unique (hj : j ∈ x.dest y) (hk : j ∈ x.dest z)
    (e : y.badge = z.badge) : y = z := by
  obtain ⟨a,h,ha⟩ := hj
  obtain ⟨b,i,hb⟩ := hk
  have eq := ha.symm.trans hb
  have : a = b := y.badge.freely (h' := i) ((congrArg badge eq).trans (Badge.act_congr e.symm rfl))
  subst b
  exact (act_inv y _ h).symm.trans ((congrArg (fun u => u.act _ h.inv) eq).trans (act_inv ..))

lemma dest_mul (hj : j ∈ x.dest y) (hk : k ∈ y.dest z) : k*j ∈ x.dest z := by
  obtain ⟨a,h,ha⟩ := hj
  obtain ⟨b,i,hb⟩ := hk
  exact ⟨_,h.mul i,by rw [mul_smul,ha,← act_smul,hb,act_mul]⟩

lemma dest_inv (hj : j ∈ x.dest y) : j⁻¹ ∈ y.dest x := by
  obtain ⟨a,h,ha⟩ := hj
  refine ⟨_,h.inv,inv_smul_eq_iff.mpr ?_⟩
  rw [← act_smul,ha,act_inv]

lemma dest_coset (hj : j ∈ x.dest y) :
    x.dest y = (j⁻¹ * ·) ⁻¹' (x.stabilizer : Set R.JAll) := by
  ext k
  change _ ↔ j⁻¹*k ∈ x.dest x
  exact ⟨fun hk => dest_mul hk (dest_inv hj), fun hk => by simpa using dest_mul hk hj⟩

lemma dest_amount {D : Setting R} (r : Reading D O)
    {ν} (hν : D.Balanced ν)
    (hj : j ∈ x.dest y) :
    ν.amount (y.event r) = ν.amount (x.event r) := by
  obtain ⟨a,h,ha⟩ := hj
  rw [← event_act y r _ h, ← ha,
    ν.amount_eq (event_clopen ..), ν.amount_eq (event_clopen ..)]
  refine hν.invariant _ _ j (fun d => ?_)
  classical
  simp only [LocallyConstant.coe_charFn, Set.indicator_apply, mem_event_smul, Pi.one_apply]

lemma dest_volume [R.Valid]
    {ι : Type} [Fintype ι] {t : ι → RootPt X (baseAlg R.k)}
    (hinj : Function.Injective t) (hb : ∀ i, (t i).badge = x.badge)
    (hon : ∀ i, (x.dest (t i)).Nonempty)
    (hall : ∀ j ∈ x.badge.stabilizer, ∃ i, j ∈ x.dest (t i))
    (ho : IsOpen (x.stabilizer : Set R.JAll)) :
    R.Haar.real x.badge.stabilizer = Fintype.card ι * R.Haar.real x.stabilizer := by
  have eq : (x.badge.stabilizer : Set R.JAll) = ⋃ i, x.dest (t i) := by
    ext j
    rw [Set.mem_iUnion]
    exact ⟨hall j, fun ⟨i,h⟩ => dest_memo h (hb i)⟩
  have v (i) : R.Haar (x.dest (t i)) = R.Haar x.stabilizer := by
    obtain ⟨j,hj⟩ := hon i
    rw [dest_coset hj]
    exact measure_preimage_mul ..
  rw [measureReal_def,measureReal_def,eq,measure_iUnion,tsum_fintype]
  · simp [v]
  · exact fun i k ne => Set.disjoint_left.mpr fun _ a b =>
      ne (hinj (dest_unique a b ((hb i).trans (hb k).symm)))
  · intro i
    obtain ⟨j,hj⟩ := hon i
    rw [dest_coset hj]
    exact (ho.preimage (continuous_const.mul continuous_id)).measurableSet

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RootPt

end

/-! Coset action covers a raw fibre. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RootPt

open Langlands

open Langlands.AG _root_.CategoryTheory Space

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
  {X : Space R.k} {H : GD X} {m : X ⟶ Y.space}

def poles (x : RootPt Y (baseAlg R.k))
    (v : Rf (m ≫ Y.base) (x.badge.low O.level)) : RootPt Y (baseAlg R.k) :=
  ⟨x.badge, m.app v, v.prop.symm⟩

variable {x : RootPt Y (baseAlg R.k)}
  {u : X (baseAlg R.k)} (eu : m.app u = x.pt)
  {F : H.Map Y.gd m} (hc : Cup.Cart F)

include eu hc

lemma dest_poles (j : R.JAll) (hj : j ∈ x.badge.stabilizer) :
    ∃ v, j ∈ x.dest (x.poles (m := m) v) := by
  obtain ⟨a,h,ha⟩ := hj
  let z := (j • x).act _ h.inv
  have e : z.badge = x.badge := by
    change (j • x.badge).act _ _ = _
    rw [ha,Badge.act_inv]
  let r : Y.gd.arr (baseAlg R.k) :=
    ⟨x.pt,_, by rw [Y.input_zero]; exact h.inv.lower le_top⟩
  obtain ⟨b,eb,_⟩ := hc.pb.exists_app r u eu.symm
  have et : m.app (H.tgt.app b) = z.pt := by
    rw [← F.tgt,eb]
    rfl
  let v : Rf (m ≫ Y.base) (x.badge.low O.level) :=
    ⟨_,by rw [comp_app,et, ← z.low,e]⟩
  refine ⟨v,_,h.inv.inv,?_⟩
  rw [show x.poles v = z from RootPt.ext e.symm et]
  exact (act_inv ..).symm

lemma poles_dest [S.CrossingLaw] [NeZero O.level]
    (hx : Charted X) (hd : DimLE X (S.overhead O.level)) (hi : IrreducibleSpace X.Pt)
    (v : Rf (m ≫ Y.base) (x.badge.low O.level)) :
    (x.dest (x.poles v)).Nonempty := by
  have e : x.badge.low O.level = (m ≫ Y.base).app u := by rw [comp_app,eu,x.low]
  obtain ⟨a,h,b,hs,ht,ha,eq⟩ := S.crossing_cart (hc.trans Y.equivariant_base.actor_cart)
    hx hd hi v u x.badge.data x.badge.data v.prop.symm e
  obtain ⟨j,hj⟩ := Badge.starry (b := x.badge) (c := x.badge.act a h) eq.symm
  refine ⟨j,a,h,RootPt.ext hj ?_⟩
  have ed := (show H.Edge b v u from ⟨hs,ht⟩).push F
  exact (ed.tgt.trans eu).symm.trans (Y.act.act_congr ((Shape.Actor.lower_refl _).symm.trans ha) ed.src)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RootPt

end
