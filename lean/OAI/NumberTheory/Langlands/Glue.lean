module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.Price
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Rational descent by coherent weighting on one chart. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {ν : D.Trace} {X Y : Space R.k}

lemma dispersion (M : r.WeightAtlas ν) : Nonempty M.Dispersion := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let s := Finset.univ.biUnion (fun i => (b.repr (M.w i)).support)
  refine ⟨{ I := ↥s, c := fun i => b i, l := fun i => b.coord i, val := fun i => ?_ }⟩
  have e := (b.linearCombination_repr (M.w i)).symm
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_subset
    (s₂ := s) (fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
    (fun _ _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_smul])] at e
  refine e.trans ?_
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => by rw [Rat.smul_def,mul_comm]; rfl

variable {M : r.WeightAtlas ν}

lemma projected_coherence [WeightAtlasAPI R] (M : r.WeightAtlas ν)
    (L : ℝ →ₗ[ℚ] ℚ) {x y} (h : M.q.app x = M.q.app y)
    (v : O.sp R.home → ℚ) :
    ∑ i, L (M.w i) * v ((M.σ i).app x) = ∑ i, L (M.w i) * v ((M.σ i).app y) := by
  obtain ⟨b,e⟩ := WeightAtlasAPI.inspect (M.q.app x)
  have a := congrArg L ((M.formula x b e (fun z => (v z : ℝ))).symm.trans
    (M.formula y b (e.trans h) _))
  have k (t : ℝ) (c : ℚ) : L (t * (c : ℝ)) = L t * c := by
    rw [mul_comm,← Rat.smul_def,map_smul,smul_eq_mul,mul_comm]
  simpa only [map_sum,k] using a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas
namespace OAI.NumberTheory.Langlands.AG.ECy
open Space _root_.CategoryTheory

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k]
  {U X : Space k} {n : ℤ}

lemma descend_single (hx : Charted X) (hd : DimLE X n) {u : U ⟶ X} (hu : PQPChart u)
    (z : ECy U n) (h : pull (pb.fst u u) z = pull (pb.snd u u) z) :
    ∃ w, pull u w = z := by
  have hf := hu.base (hu.domain.rep hx u) (pb.isPullback u u)
  have hs := hu.base (hu.domain.rep hx u) (pb.isPullback u u).flip
  have e := congrArg (eval (𝟙 _)) h
  rw [eval_pull hf.etale hf.domain.chart,eval_pull hs.etale hf.domain.chart,
      Category.id_comp,Category.id_comp] at e
  obtain ⟨w,hw⟩ := glue_single hx hd hu (eval_grade (𝟙 _) z) (by
    rw [compat hf hu.domain.chart _ (Category.comp_id _),
        compat hs hu.domain.chart _ (Category.comp_id _),e])
  refine ⟨w,eval_injective hu.charted (hu.dimLE hx hd) hu.domain.chart
    (.of_surjective fun x => ⟨x,ptMap_id x⟩) ?_⟩
  rw [eval_pull hu.etale hu.domain.chart,Category.id_comp,hw]

end OAI.NumberTheory.Langlands.AG.ECy

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas

open Langlands
open Langlands.AG Space _root_.CategoryTheory

/- For an étale projection, maps over the base that share
a value agree on a neighbourhood of that point. -/
@[expose] def Echo {k : Type} [Field k] {X Y : Space k} (f : X ⟶ Y) : Prop :=
  ∀ {U : Space k} {a b : U ⟶ X}, a ≫ f = b ≫ f → ∀ {x : U (baseAlg k)}, a.app x = b.app x →
    ∃ (T : Space k) (j : T ⟶ U), OpenImm j ∧ ratPt x ∈ Set.range (ptMap j) ∧ j ≫ a = j ≫ b

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {ν : D.Trace} {U X Y : Space R.k}
  [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k] [ChartDimAPI R.k] [Steam R.k] [ECyAPI R.k]

private lemma echo_coeff {f : X ⟶ Y} (h : Echo f)
    (hu : Charted U) {n} (hd : DimLE U n)
    {a b : U ⟶ X} (ha : MiniEtale a) (hb : MiniEtale b)
    (e : a ≫ f = b ≫ f) {p} (hp : HasDim p n)
    {x : U (baseAlg R.k)} (sp : p ⤳ ratPt x)
    (hx : a.app x = b.app x)
    (z : ECy X n) :
    ECy.coeff p (ECy.pull a z) = ECy.coeff p (ECy.pull b z) := by
  obtain ⟨T,j,hj,r,eq⟩ := h e hx
  obtain ⟨q,rfl⟩ := sp.mem_open hj.isOpen r
  have ht := hu.openImm hj
  obtain ⟨c,hc,w⟩ := ECy.coeff_pull hu ht hj.etale hd q
    ((ht.hasDim_etale hu hj.etale q).mp hp)
  apply mul_left_cancel₀ hc.ne'
  rw [← w,← w,Steam.pull_comp (.of_etale hj.etale) ha,
      Steam.pull_comp (.of_etale hj.etale) hb,eq]

variable [WeightAtlasAPI R] {M : r.WeightAtlas ν}
  {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}

lemma Wheel.ascend (h : M.Wheel f g a)
    (hg : PerfectQP Y) (hc : Charted (S.atlas O.level))
    (he : Echo a)
    {n} (hd : DimLE Y n) (L : ℝ →ₗ[ℚ] ℚ) (z : ECy X n) :
    ∃ w, M.Gauges L f g a z w := by
  classical
  have hu := M.chart.base (hg.rep hc g) h.low.flip
  refine (ECy.descend_single hg.charted hd hu
    (∑ i, L (M.w i) • ECy.pull (h.t i) z) ?_).imp fun w e => ⟨h,e⟩
  let T := pb h.u h.u
  let a₁ := pb.fst h.u h.u
  let a₂ := pb.snd h.u h.u
  have s := pb.isPullback h.u h.u
  have h₁ := hu.base (hu.domain.rep hg.charted h.u) s
  have h₂ := hu.base (hu.domain.rep hg.charted h.u) s.flip
  have dt := h₁.dimLE hu.charted (hu.dimLE hg.charted hd)
  refine ECy.ext_coeff h₁.charted dt fun p hp => ?_
  obtain ⟨x,hx⟩ := h₁.charted.exists_ratPt
    (isClosed_closure.isLocallyClosed (s := closure {p}))
    ⟨p,subset_closure rfl⟩
  let v (y : O.sp R.home) : ℚ := Classical.epsilon fun r =>
    ∃ b : T ⟶ X, MiniEtale b ∧ b ≫ a = a₁ ≫ h.u ∧ f.app (b.app x) = y ∧
      r = ECy.coeff p (ECy.pull b z)
  have hit {b : T ⟶ X} (m : MiniEtale b) (e : b ≫ a = a₁ ≫ h.u) :
      ECy.coeff p (ECy.pull b z) = v (f.app (b.app x)) := by
    have : ∃ b' : T ⟶ X, MiniEtale b' ∧ b' ≫ a = a₁ ≫ h.u ∧
        f.app (b'.app x) = f.app (b.app x) ∧
        v (f.app (b.app x)) = ECy.coeff p (ECy.pull b' z) :=
      Classical.epsilon_spec (p := fun r => ∃ b' : T ⟶ X, MiniEtale b' ∧
        b' ≫ a = a₁ ≫ h.u ∧ f.app (b'.app x) = f.app (b.app x) ∧
        r = ECy.coeff p (ECy.pull b' z)) ⟨_, b,m,e,rfl,rfl⟩
    obtain ⟨b',m',e',eq,vv⟩ := this
    rw [vv]
    exact echo_coeff he h₁.charted dt m m' (e.trans e'.symm) hp
      (specializes_iff_mem_closure.mpr hx)
      (h.base.app_ext eq.symm (by rw [← comp_app,← comp_app,e,e'])) z
  have side {j : T ⟶ h.V} (hj : PQPChart j) (e : j ≫ h.u = a₁ ≫ h.u) :
      ECy.coeff p (ECy.pull j (∑ i, L (M.w i) • ECy.pull (h.t i) z)) =
      ∑ i, L (M.w i) * v ((M.σ i).app ((j ≫ h.l).app x)) := by
    have m := MiniEtale.of_etale hj.etale
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,Steam.pull_comp m (h.etale i),
      hit (m.comp (h.etale i)) (by rw [Category.assoc,h.over,e]),
      ← comp_app, ← comp_app,Category.assoc,Category.assoc,(h.high i).w]
  rw [side h₁ rfl, side h₂ s.w.symm]
  exact M.projected_coherence L
    (by rw [← comp_app,← comp_app,Category.assoc,Category.assoc,h.low.w,
      ← Category.assoc, s.w, Category.assoc]) v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas
