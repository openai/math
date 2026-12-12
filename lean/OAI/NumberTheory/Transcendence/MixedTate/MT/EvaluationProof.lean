module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Forms
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
import OAI.NumberTheory.Transcendence.Curves.Integrals.LiStep
import OAI.NumberTheory.Transcendence.Groups.RSys.PeriodUniversal
import OAI.NumberTheory.Transcendence.Groups.RSys.Entry
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.Groups.Group.Model
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor

/-!
# Mixed Tate period evaluation

We have comparison genericity over qbar. The torsor is the same on
passing from K models to qbar, by the categorical equivalence. This
implies genericity and, moreover, the requisite disjointness from
algebraic numbers: a relation with algebraic coefficients holds
identically on the torsor, which is defined over K.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups RSys Pred Matrix

variable {K : IntermediateField ℚ ℂ} (le : K ≤ qbar)
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K HT n}

lemma lifts (h : GoodForm K) (x : localMT K X) {U} (u : (wide X).IsSub U) : X.IsSub U := by
  obtain ⟨_, _, f, hf, m, rfl⟩ := u.exists_mono
  obtain ⟨_, _, y, g, hg, d⟩ := h.ess (Forms.closed.mono (h.sends x) hf m)
  rw [← mat_range_mul_of_surjective d.2]
  exact ((h.ff y x _).mpr (hf.comp hg)).range

include le

lemma same [Chevalley] (h : GoodForm K) (x : localMT K X) :
    X.group = (wide X).group := by
  let H := wide X
  obtain ⟨e, v, q, _, hv⟩ := Chevalley.line ℚ _ H.zClosed_group H.definedOver_group
  have m : (H.eval e).IsSub (ℂ ∙ v) := by
    refine isSub_iff_gen.mpr ⟨q.definedOver_span, ?_⟩
    intro i z hz
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mulVec_smul, eval_gen]
    exact Submodule.smul_mem _ _ ((hv _).mp (H.gen_mem_group i))
  have d := lifts h ((closed_localMT K).eval x e) m
  refine le_antisymm (X.group_minimal H.zClosed_group H.definedOver_group (fun i => (hv _).mpr ?_))
    (X.group_restrict_le le id)
  rw [← eval_gen]
  exact d.stable_gen i (Submodule.mem_span_singleton_self v)

def Strong (p : Pred K HT) : Prop :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K HT n⦄, p X → zClosureOver qbar {X.P} = X.torsor

lemma strong [Ensemble] [GeometricGeneric] [Chevalley]
    (geo : MTGeo) (h : GoodForm K) {p : Pred K HT} (incl : p ≤ localMT K) : Strong p := by
  have := isAlg _ le
  have m : Systems (algebraMap K ℂ) ≤ IsMixedTate :=
    Arch.systems_le (show (algebraMap qbar ℂ).comp (IntermediateField.inclusion le).toRingHom = _ from rfl)
  intro _ _ _ X xp
  have x := Pred.apply_le incl xp
  have g := geometric_generic.generic (Pred.apply_le geo (Pred.apply_le m (h.sends x)))
  rw [torsor, same le h x]
  exact g

lemma Strong.generic {p : Pred K HT} (hp : Strong p) (c : p.TensorClosed) : p.GenericCategory where
  toTensorClosed := c
  generic {n} _ _ {X} x := by
    rw [X.generic_iff_subset, ← hp x]
    exact zClosureOver_minimal subset_zClosureOver zClosed_zClosureOver
      (definedOver_zClosureOver.weaken le)

omit le

/-- Common system of all entries in a finite list. -/
lemma simultaneous {p : Pred K HT} (c : p.TensorClosed) {ι : Type} (I : Finset ι)
    (w : ι → ℂ) (m : ∀ i, w i ∈ p.periodRing) :
    ∃ (n : FI) (X : RSys K HT n), p X ∧ Nonempty n ∧
      ∀ i ∈ I, ∃ a b, X.P a b = w i := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨.of Unit, _, c.unit, ⟨()⟩, by simp⟩
  | @insert i I h ih =>
    obtain ⟨_, _, x, ⟨j⟩, u⟩ := ih
    obtain ⟨_, _, y, a, b, e⟩ := c.entry (m i)
    refine ⟨.of _, _, c.sum x y, ⟨.inl j⟩, fun k his => ?_⟩
    rcases Finset.mem_insert.mp his with rfl|his
    · exact ⟨.inr a, .inr b, e⟩
    · obtain ⟨a', b', e'⟩ := u k his
      exact ⟨.inl a', .inl b', e'⟩

lemma Strong.sep {p : Pred K HT} (hp : Strong p) (c : p.TensorClosed)
    {ι : Type} (I : Finset ι) (u w : ι → ℂ)
    (a : ∀ i, u i ∈ qbar) (li : LinearIndependent K u) (m : ∀ i, w i ∈ p.periodRing)
    (e : ∑ i ∈ I, u i * w i = 0) : ∀ i ∈ I, w i = 0 := by
  obtain ⟨n, X, x, hn, hw⟩ := simultaneous c I w m
  choose! j k r using hw
  let f (y : GL n ℂ) := ∑ i ∈ I, u i * y (j i) (k i)
  have hf : Regular f := by unfold f; fun_prop
  have he : EquivariantOver qbar f := by
    intro σ h y
    simp only [f, twist_complex, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show σ (u i) = u i from h ⟨_, a i⟩]
    rfl
  have hz (y : X.torsor) : f y.val = 0 := by
    refine hf.eq_zero_of_mem_zClosureOver he ?_ ((hp x).ge y.property)
    rintro _ rfl
    exact (Finset.sum_congr rfl fun i hi => by rw [r i hi]).trans e
  have q i : RationalOn K (fun y : X.torsor => y.val (j i) (k i)) := fun _ _ _ _ _ => rfl
  intro i hi
  rw [← r i hi]
  exact congrFun (X.definedOver_torsor.eq_zero_of_sum li q hz i hi) X.PElt

include le

lemma Strong.injective {p : Pred K HT} (hp : Strong p) (c : p.TensorClosed)
    {A : Subalgebra K ℂ} (h : A ≤ p.periodRing) : Function.Injective (evalOver le A) := by
  let := inQbar le
  have : IsScalarTower K qbar ℂ := .of_algebraMap_eq (fun _ => rfl)
  let inc := IsScalarTower.toAlgHom K qbar ℂ
  intro z t e
  rw [← sub_eq_zero, ← map_sub] at e
  rw [← sub_eq_zero]
  generalize z - t = r at *
  obtain ⟨ι, I, a, b, li, rfl⟩ := tensor_sum_linearIndependent r
  rw [evalOver, map_sum] at e
  simp only [Algebra.TensorProduct.lift_tmul] at e
  have z := hp.sep c I (fun i => inc (a i)) (fun i => (b i).val) (fun i => (a i).property)
    (li.map' inc.toLinearMap (LinearMap.ker_eq_bot.mpr inc.injective))
    (fun i => h (b i).property) e
  exact Finset.sum_eq_zero fun i hi => by rw [show b i = 0 from Subtype.ext (z i hi), TensorProduct.tmul_zero]

open PathSpan Curves Hoffman

lemma mzv_local [Ensemble] [ChangeLaw] [FreeLine] (hr : Realization) :
    mzvAlgebra K ≤ (localMT K).periodRing := by
  have := isAlg _ le
  have hm (n) : localMT K (Forms.tall K (liMatrix 1 n)) := by
    have hp (i) : liPole 1 i ∈ K := by
      cases i
      · exact K.zero_mem
      · exact K.inv_mem K.one_mem
    apply Forms.of_system le
    refine pred_pathMatrix_tangent Forms.closed ?_ hp ⟨K.zero_mem, K.one_mem⟩
      ⟨K.one_mem, K.neg_mem K.one_mem⟩ n
    intro α _ _ p x y hp hx hy dx dy ne n
    let c : Config K :=
      { α := α
        p := ⟨fun i => ⟨p i, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩
        src := ⟨x.1, hx.1⟩
        tgt := ⟨y.1, hy.1⟩
        src_ne i e := (mem_poleDomain ..).mp dx i (congrArg Subtype.val e)
        tgt_ne i e := (mem_poleDomain ..).mp dy i (congrArg Subtype.val e)
        ne e := ne (congrArg Subtype.val e) }
    exact systems_path (algebraMap K ℂ) Ensemble.path c n _ (pathMatrix_isPathMatrix dx dy n)
  let R := (localMT K).periodRing
  have ha (w : List Bool) : associator w ∈ R := by
    obtain ⟨c,hc⟩ := (TMatrix.mem_bet_iff_sum ..).mp (liMatrix_straight .one w.length)
    have e := congrFun hc ⟨w,le_rfl⟩
    rw [Finset.sum_apply] at e
    change _ = associator w at e
    rw [← e]
    exact sum_mem fun i _ => (R.toSubmodule.restrictScalars ℚ).smul_mem _ (mem_periodRing (hm _) _ _)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨s, hs, rfl⟩
  have h := ha (code s)
  rw [hr _ associator_kz s hs] at h
  have hu := R.mul_mem (pow_mem (neg_mem R.one_mem) s.length) h
  rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hu

omit le

public theorem Evaluation.assemblyStep [Ensemble] [ChangeLaw] [GeometricGeneric] [Chevalley]
    [FreeLine] (geo : MTGeo) (hr : Realization) : Evaluation := by
  intro K le
  have := isAlg K le
  refine ⟨mzv_local le hr, fun p c incl => ?_⟩
  have g := strong le geo (Forms.good le) incl
  exact ⟨⟨p.periodComparison, p.periodSpecialize_val,
    fun _ _ _ _ => (g.generic le c).bijective_periodSpecialize⟩, fun _ => g.injective le c⟩

end OAI.NumberTheory.Transcendence.MixedTate.MT
