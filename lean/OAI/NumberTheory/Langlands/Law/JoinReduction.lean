module

public import OAI.NumberTheory.Langlands.Law.Shift
public import OAI.NumberTheory.Langlands.LawKernel
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Shift averaging compatible join

Given a (need not be compatible) law on the joint shape with the prescribed
two sides and the kernel **upper** bound, average by shifts to achieve
invariance without losing the bound. The exchange principle, through
`ShiftBalance`, makes the result compatible, so it attains equality. This replaces taking rank-maximal objects surviving all
shifts; in our argument descent can be restored *a posteriori* (by mixing),
so no extremality is needed here once we have a simultaneous upper bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}
  {P : TLaw B A} {Q : TLaw D A}

/-- Two sides prescribed. -/
structure Crossing {F : ModFun S U} {G : ModFun S V}
    (J : ModCocone F G) (P : TLaw B A) (Q : TLaw D A) (R : TLaw J.cat A) : Prop where
  real : Realizable R
  left : R.pull J.left = P
  right : R.pull J.right = Q

/-- A rank floor holding after every positive-length internal shift. -/
def RankFloor (S : ActionA C A) (L : TLaw C A) {x y : C} (f : Mor x y) (d : ℝ) :=
  ∀ b : A, 0 < len A b → d * len A b ≤ L.rk (S.map f (aid b))

end OAI.NumberTheory.Langlands.Law
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open Set

section Fixed

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
  {K : Set E}

private theorem fixed_one (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (f : E →L[ℝ] E) (hf : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  let d := f - ContinuousLinearMap.id ℝ E
  suffices 0 ∈ d '' K by
    obtain ⟨x,hx,e⟩ := this
    exact ⟨x,hx, sub_eq_zero.mp e⟩
  by_contra h
  obtain ⟨g, r, hr, hg⟩ := geometric_hahn_banach_point_closed
    (hc.linear_image d.toLinearMap) ((hK.image d.continuous).isClosed) h
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne g.continuous.continuousOn
  have lt : g 0 < g (f x - x) := hr.trans (hg _ ⟨x,hx,rfl⟩)
  rw [map_zero, map_sub, sub_pos] at lt
  exact lt.not_ge (hmax (hf hx))

private theorem fixed (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    {I : Type*} (f : I → (E →L[ℝ] E)) (hf : ∀ i, MapsTo (f i) K K)
    (h : ∀ i j x, x ∈ K → f i (f j x) = f j (f i x)) :
    ∃ x ∈ K, ∀ i, f i x = x := by
  classical
  let t i := {x | f i x = x}
  have ht i : IsClosed (t i) := isClosed_eq (f i).continuous continuous_id
  have ht' i : Convex ℝ (t i) := by
    unfold t
    intro x hx y hy a b _ _ _
    rw [mem_ofPred] at hx hy ⊢
    rw [map_add, map_smul, map_smul, hx, hy]
  suffices (K ∩ ⋂ i, t i).Nonempty by
    simpa only [Set.Nonempty, mem_inter_iff, mem_iInter, t, mem_ofPred] using this
  apply hK.inter_iInter_nonempty t ht
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hne
  | @insert i s _ ih =>
    obtain ⟨x,hx,hi⟩ := fixed_one
      (hK.inter_right (isClosed_iInter fun j => isClosed_iInter fun _ => ht j))
      (hc.inter (convex_iInter fun j => convex_iInter fun _ => ht' j)) ih (f i) (by
        intro x hx
        simp only [mem_inter_iff, mem_iInter, t, mem_ofPred] at hx ⊢
        exact ⟨hf i hx.1, fun j hj => by rw [h j i x hx.1, hx.2 j hj]⟩)
    refine ⟨x,hx.1,?_⟩
    refine mem_iInter₂.mpr fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact mem_iInter₂.mp hx.2 j hj

end Fixed

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [AllLengths A] [Calc] [Conic]
  {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}
  {F : ModFun S U} {G : ModFun S V} {J : ModCocone F G}
  {P : TLaw B A} {Q : TLaw D A}

omit [AllLengths A] [Conic] in
private theorem crossCompact (hg : J.Good) :
    IsCompact {R | Crossing J P Q R} := by
  refine laws_compact ?_ (fun _ h => h.real) ?_
  · have t : {R | Crossing J P Q R} =
        {R | Realizable R} ∩ {R | R.pull J.left = P} ∩ {R | R.pull J.right = Q} := by
      ext
      simp only [mem_inter_iff, mem_ofPred]
      exact ⟨fun h => ⟨⟨h.real,h.left⟩,h.right⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩⟩
    rw [t]
    exact (isClosed_realizable.inter (isClosed_eq (continuous_pull _) continuous_const)).inter
      (isClosed_eq (continuous_pull _) continuous_const)
  · intro x
    obtain ⟨u,v,⟨e⟩⟩ := hg.span x
    refine ⟨P.mass u + Q.mass v, ?_⟩
    intro R h
    change Crossing _ _ _ _ at h
    rw [h.real.mass_iso e, h.real.mass_bip, ← h.left, ← h.right,
      TLaw.pull_mass, TLaw.pull_mass]

omit [Calc] in
private theorem crossConvex : Convex ℝ {R | Crossing J P Q R} := by
  intro R hr T ht a b ha hb hab
  change Crossing _ _ _ _ at hr ht ⊢
  constructor
  · exact Conic.plus (Conic.mul hr.real ha) (Conic.mul ht.real hb)
  · change a • R.pull _ + b • T.pull _ = _
    rw [hr.left, ht.left, ← add_smul, hab, one_smul]
  · change a • R.pull _ + b • T.pull _ = _
    rw [hr.right, ht.right, ← add_smul, hab, one_smul]

private def trShift (S : ActionA C A) (a : A) : TLaw C A →L[ℝ] TLaw C A :=
  (len A a)⁻¹ •
    { toFun := fun L => L.pull (S.right a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pull _ }

omit [Conic] [AllLengths A] in
private theorem trComm {R : TLaw C A} (h : Realizable R) (S : ActionA C A) (a b : A) :
    trShift S a (trShift S b R) = trShift S b (trShift S a R) := by
  change (len A a)⁻¹ • (len A b)⁻¹ • R.pull ((S.right a).seq (S.right b)) =
    (len A b)⁻¹ • (len A a)⁻¹ • R.pull ((S.right b).seq (S.right a))
  rw [h.pull_iso (shiftCommAI S a b), smul_comm]

omit [Conic] [AllLengths A] in
private theorem trSide {R : TLaw B A} (h : Realizable R) {P : TLaw C A}
    (hp : Compatible S P) (i : ModFun S U) (hi : R.pull i = P)
    (a : A) (ha : 0 < len A a) :
    (trShift U a R).pull i = P := by
  let e : AI (i.toAF.seq (U.right a)) ((S.right a).seq i.toAF) :=
    ⟨fun x => i.move x a, fun f => i.natural f (aid a)⟩
  change (len A a)⁻¹ • R.pull (i.toAF.seq (U.right a)) = P
  rw [h.pull_iso e, ← TLaw.pull_pull, hi, hp.shift, inv_smul_smul₀ ha.ne']

private theorem trPreserves (hp : Compatible U P) (hq : Compatible V Q)
    {R : TLaw J.cat A} (h : Crossing J P Q R) (a : A) (ha : 0 < len A a) :
    Crossing J P Q (trShift J.action a R) where
  real := Conic.mul (h.real.pull _) (inv_nonneg.mpr ha.le)
  left := trSide h.real hp _ h.left a ha
  right := trSide h.real hq _ h.right a ha

omit [AllLengths A] [Conic] in
private theorem trFloor {R : TLaw C A} (hr : Realizable R) {x y : C} {f : Mor x y} {d}
    (h : RankFloor S R f d) (a : A) (ha : 0 < len A a) :
    RankFloor S (trShift S a R) f d := by
  intro b hb
  have e := hr.respectsSplit.sq _ _ (S.assoc_nat f (aid b) (aid a))
  rw [tMap_aid] at e
  change _ ≤ (len A a)⁻¹ * R.rk (S.map (S.map f (aid b)) (aid a))
  rw [e, le_inv_mul_iff₀ ha, mul_comm (len A a),mul_assoc,← len_tObj]
  exact h _ (by rw [len_tObj]; exact mul_pos hb ha)

private def floorSet (S : ActionA C A) (R : TLaw C A) :=
  ⋂ (x : C), ⋂ (y : C), ⋂ (f : Mor x y), ⋂ d, ⋂ (_ : RankFloor S R f d), ⋂ (b : A), ⋂ (_ : 0 < len A b),
    {T : TLaw C A | d * len A b ≤ T.rk (S.map f (aid b))}

omit [TensorMeasured A] [AllLengths A] [Calc] [Conic] in
private theorem mem_floor {R T : TLaw C A} :
    T ∈ floorSet S R ↔ ∀ {x y} (f : Mor x y) d, RankFloor S R f d → RankFloor S T f d := by
  simp only [floorSet,mem_iInter,mem_ofPred]
  rfl

omit [TensorMeasured A] [AllLengths A] [Calc] [Conic] in
private theorem floor_closed (S : ActionA C A) (R : TLaw C A) :
    IsClosed (floorSet S R) := by
  repeat' apply isClosed_iInter; intro
  exact isClosed_le continuous_const (continuous_rk _)

omit [TensorMeasured A] [AllLengths A] [Calc] [Conic] in
private theorem floor_convex (S : ActionA C A) (R : TLaw C A) :
    Convex ℝ (floorSet S R) := by
  intro r hr t ht a b ha hb hab
  rw [mem_floor] at hr ht ⊢
  intro _ _ f d h i hi
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hr f d h i hi) ha)
    (mul_le_mul_of_nonneg_left (ht f d h i hi) hb))
  rw [← add_mul, hab, one_mul]

/-- A compatible crossing retaining all rank floors, by averaging shifts. -/
public theorem average_crossing (balance : ShiftBalance A) (hg : J.Good)
    (hp : Compatible U P) (hq : Compatible V Q)
    {R : TLaw J.cat A} (hR : Crossing J P Q R) :
    ∃ T, Crossing J P Q T ∧ Compatible J.action T ∧
      ∀ {x y} (f : Mor x y) d, RankFloor J.action R f d → d ≤ T.rk f := by
  obtain ⟨T,⟨h,w⟩,hf⟩ := fixed ((crossCompact hg (P := P) (Q := Q)).inter_right
    (floor_closed J.action R)) (crossConvex.inter (floor_convex ..))
    ⟨R,hR,mem_floor.mpr fun _ _ h => h⟩
    (fun a : {a : A // 0 < len A a} => trShift J.action a.val)
    (fun a _ h => ⟨trPreserves hp hq h.1 a.val a.prop,
      mem_floor.mpr fun f d k => trFloor h.1.real (mem_floor.mp h.2 f d k) _ a.prop⟩)
    (fun a b _ h => trComm h.1.real _ a.val b.val)
  change Crossing _ _ _ _ at h
  refine ⟨T,h,balance h.real ?_ ?_,?_⟩
  · intro a ha
    have e : (len A a)⁻¹ • T.pull (J.action.right a) = T := hf ⟨a,ha⟩
    exact (inv_smul_eq_iff₀ ha.ne').mp e
  · intro x
    obtain ⟨u,v,⟨e⟩⟩ := hg.span x
    have hl : BalancedAt J.action T (J.left u) :=
      .modFun h.real J.left (by rw [h.left]; exact hp.balancedAt _)
    have hr : BalancedAt J.action T (J.right v) :=
      .modFun h.real J.right (by rw [h.right]; exact hq.balancedAt _)
    exact (hl.bip hr h.real).iso e.symm h.real
  · intro _ _ f d k
    have t := mem_floor.mp w f d k (tUnit A) (by rw [len_tUnit]; exact zero_lt_one)
    rwa [h.real.respectsSplit.sq _ _ (J.action.unit_nat f),len_tUnit,mul_one] at t

public theorem join_of_crossing (balance : ShiftBalance A) (hg : J.Good)
    (hp : Compatible U P) (hq : Compatible V Q)
    {R : TLaw J.cat A} (hR : Crossing J P Q R)
    (upper : ∀ x r, KernelBound S (P.pull F) (Q.pull G) x r →
      (P.pull F).mass x - r ≤ R.rk (J.edge x)) :
    ∃ T, IsJoining J P Q T := by
  obtain ⟨T,h,k,w⟩ := average_crossing balance hg hp hq hR
  refine ⟨T, .of_upper k h.left h.right (fun x => ?_)⟩
  have e : T.mass (J.left (F x)) = (P.pull F).mass x := by
    rw [← h.left,TLaw.pull_mass,TLaw.pull_mass]
  change T.mass (J.left (F x)) - _ ≤ _
  rw [e, sub_le_comm]
  apply w
  intro b hb
  let p := hp.modFun F
  let q := hq.modFun G
  have eq : R.rk (J.action.map (J.edge x) (aid b)) = R.rk (J.edge (S x b)) :=
    hR.real.respectsSplit.sq _ _ (J.bridge.natural_move x b)
  rw [sub_mul,← p.mass_mul,eq]
  exact upper _ _ ((KernelBound.kernel_bound p q.realizable x).shift p.realizable q.realizable hb)

end OAI.NumberTheory.Langlands.Law
