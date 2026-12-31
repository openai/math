module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Frill
public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.LoomEuler
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection

/-!
# Recognizing weft by self-excess
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]
open Space

variable {X : Space k}
variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [TileOrientation p k n E]

section
variable [BMLaws (Space k)] [Grass.API] [ThreadLaws p k n E] [FlatBasic k] [GrassChowAPI k]
  [ChernAPI k] [LoomEulerLaw k n E]

lemma fiber_mass {f : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
    (P : IsPullback f (toPt _) (a.tileBase p k) z) :
    ((a.tileOrient p k).base P).integral (A.pull f (chern (a.frill p k) a.dim)) =
      a.selfScalar • 1 := by
  let M := latSpace.red p k n (E := E)
  let F e := (QC.pull z).obj (M e)
  have rk e : (F e).HasRank n := (latSpace.hasRank_red ..).pull z
  have Q := a.spool_square M z
  obtain ⟨t,ht,hw⟩ := Q.exists_lift (f ≫ a.thread p k) (toPt _)
    (by rw [Category.assoc, thread_base, P.w])
  obtain ⟨e,eq⟩ := a.thread_post_base p k P Q ht.symm hw
  rw [← a.integral_nilradical F rk, ← eq, Op.integral_post]
  · have h := (a.hasRank_nilradical M).isBundle
    rw [frill, chern_pull h, ← A.pull_comp, ← ht, A.pull_comp,
      ← chern_pull h, spool_nilradical]
  · exact (a.tower_loom F rk).proper
  · exact e.proper
end

open MvPolynomial in
lemma fiber_scalar [MossLaw p k n E]
    {f : X ⟶ a.tile p k} {z : pt k ⟶ latSpace p k n E}
    (P : IsPullback f (toPt _) (a.tileBase p k) z) (r : A X) (hr : r.HasDegree 0) :
    ∃ q : ℚ, r = q • 1 := by
  obtain ⟨ξ,h,e⟩ := MossLaw.represent a P (q := 0) hr
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_zero, Submodule.mem_one] at h
  obtain ⟨q,rfl⟩ := h
  exact ⟨q, by rw [← e, AlgHom.commutes, Algebra.smul_def, mul_one]⟩

variable [TileOrientationLaws p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

omit [Finite E] [Orientation k] in
lemma divide_by_weft (α : Op (a.tileChain p k)) (h : α.HasDegree a.dim) :
    ∃ γ : A (a.tile p k), γ.HasDegree 0 ∧
      α = (a.weft p k).thenAs γ (Category.id_comp _) := by
  obtain ⟨γ,e,d⟩ := (a.tileOrient_strong ..).exists_divide (.id _) (Category.id_comp _)
    ((chain.orient ..).thenAs α (a.tileChain_src ..))
  refine ⟨γ, ?_, ?_⟩
  · have d := d _ ((chain.orient_strong ..).degree.thenAs h _)
    rwa [a.wordDim_eq, show -(↑(2*a.dim) : ℤ) + a.dim - -a.dim = 0 by omega] at d
  · have t := (a.tileChain_proper p k).rep
    apply (chain.orient_strong ..).cancel t (a.tileChain_src ..)
    rw [← Op.assoc _ _ _ (chain.orient_strong ..).rep t (.id _)
      (a.tileChain_src ..) (Category.id_comp _), orient_weft, e]

variable [Grass.API] [ThreadLaws p k n E] [FlatBasic k] [GrassChowAPI k]
  [BMLaws (Space k)] [ChernAPI k] [LoomEulerLaw k n E]
  [WeftSelfPair p k n E] [MossLaw p k n E]
  [IsAlgClosed k] [OpDetectAPI k]

theorem weft_recognize (α : Op (a.tileChain p k)) (h : α.HasDegree a.dim)
    (e : α.base (a.tileChain_self ..) = chern (a.frill p k) a.dim) :
    α = a.weft p k := by
  obtain ⟨γ,d,rfl⟩ := a.divide_by_weft p k α h
  let cu := (a.weft p k).base (a.tileChain_self ..)
  have t := (a.tileChain_proper p k).rep
  have c : chern (a.frill p k) a.dim = γ * cu := by
    rw [← e, Op.thenAs_base _ _ t (.id _) (a.tileChain_self ..) (.id_horiz _)
      (Category.id_comp _), Op.base_id, A.mul_def]
  suffices γ = 1 by rw [this, A.one_def, Op.thenAs_unit _ t]
  rw [← sub_eq_zero]
  refine OpDetectAPI.zero ((Op.graded _ 0).sub_mem d (Op.HasDegree.one _)) ?_
  intro x
  let z := x ≫ a.tileBase p k
  let f := pb.fst (a.tileBase p k) z
  have P : IsPullback f (toPt _) (a.tileBase p k) z := pb.isPullback ..
  obtain ⟨i,hi,-⟩ := P.exists_lift x (𝟙 _) (Category.id_comp _).symm
  obtain ⟨q,hq⟩ := a.fiber_scalar p k P (A.pull f γ) (d.pull f)
  have m := a.fiber_mass p k P
  rw [c, map_mul, hq, smul_mul_assoc, one_mul, map_smul,
    ← Op.pull_integral _ (a.tileBase_proper ..) P cu,
    show (a.tileOrient p k).integral cu = _ from a.weft_self_pair p k,
    map_smul, map_one, smul_comm q] at m
  rw [map_sub, map_one, sub_eq_zero, ← hi, A.pull_comp, hq, map_smul, map_one]
  exact smul_right_injective _ a.selfScalar_ne m

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
