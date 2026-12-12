module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Final
public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Frame
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Simple
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysReduction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PairGenProof
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# The companions theorems for geometric systems
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {geo gen : Pred K}

lemma Base.fields (b : Base geo gen) : FieldBounds geo gen where
  global_iff {n} U := by
    constructor
    · intro hu
      obtain ⟨m,X,hx,f,hf,hi⟩ := hu.embedding b.toContext
      let E := IntermediateField.adjoin ℚ (Set.range (fun x : m.α × n.α => f x.1 x.2))
      have : FiniteDimensional ℚ E := by
        apply IntermediateField.finiteDimensional_adjoin
        rintro _ ⟨⟨i,j⟩,rfl⟩
        exact (mem_algebraicClosure_iff.mp (isRationalPoint_iff_mem.mp
          (isRationalPoint_matrix_iff.mp hf.rat i j))).isIntegral
      refine ⟨E, NumberField.of_module_finite ℚ E,
        (b.toContext.obj hx E).of_sub b.toContext ⟨?_, hf.inter⟩ hi⟩
      exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_iff_mem.mpr
        (IntermediateField.subset_adjoin _ _ ⟨(i,j),rfl⟩)
    · rintro ⟨E,_,hu⟩
      exact hu.mono (nf_le_qbar E)
  local_bound {n p} j _ hr := by
    obtain ⟨U,hu,rfl⟩ := hr.lift b
    obtain ⟨m,X,hx,f,hf,hi⟩ := hu.embedding b.toContext
    obtain ⟨q,hq⟩ := minj_iff_leftInverse.mp hi
    let u : (m.α × n.α) ⊕ (n.α × m.α) → PadicAlgCl p :=
      Sum.elim (fun x => j.symm (f x.1 x.2)) (fun x => j.symm (q x.1 x.2))
    let k := IntermediateField.adjoin ℚ_[p] (Set.range u)
    have uk : ∀ i, u i ∈ k := fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
    refine ⟨k, IntermediateField.finiteDimensional_adjoin
      (fun _ _ => Algebra.IsIntegral.isIntegral _), fun g i j' => ?_⟩
    rw [Fam.realize, ← Matrix.one_mul (M := (U _).val), ← hq,
      Matrix.mul_assoc, hf.inter, Matrix.mul_apply, map_sum]
    refine k.sum_mem fun a _ => ?_
    rw [map_mul, Matrix.mul_apply, map_sum]
    refine k.mul_mem (uk (.inr (i,a))) (k.sum_mem fun a' _ => ?_)
    rw [map_mul]
    refine k.mul_mem ?_ (uk (.inl (a',j')))
    change j.symm (j (algebraMap ℚ_[p] _ _)) ∈ _
    rw [j.symm_apply_apply]
    exact k.algebraMap_mem _

open AlgebraicGeometry Cell

variable [RealizationKit] {pp : Deep.PP} [SysFacts pp]

lemma witnesses [FrameRule.Reduction] [Geo.Mixed]
    (K : IntermediateField ℚ ℂ) [NumberField K] :
    Witnesses (Geometric pp) (Projective pp K) := by
  rintro w _ _ X hx hw
  obtain ⟨A,i,a,_,_,rfl,n,r,hr⟩ := Geometric.pure_source hx hw
  let Y := r.sys pp ⊥
  have hy : Y.PureWeight RI.hod i := r.arch_pureWeight ⊥
  refine ⟨n,Y.tateTwist tateSys a,(sysRule pp ⊥).closed.tateTwist
    ((sysRule pp ⊥).geometric_rat r) (geometric_tateSys pp) a,
    hy.tateTwist tateSys_tateAction a, ?_⟩
  rw [RSys.base_tateTwist, show Y.base bot_le = r.sys pp K from Frames.base_sys ..]
  refine ⟨?_,hr⟩
  let B := A.baseChange (Sp.map (algebraMap ℚ K))
  have c := Along.isCart_singleCart (A.cart (Sp.map (algebraMap ℚ K)))
  have e : (algebraMap K ℂ).comp (algebraMap ℚ K) = algebraMap _ _ := Subsingleton.elim ..
  have E : (r.along c e).sys pp K = r.sys pp K :=
    (sysRule_natural pp (nf_le_qbar K)).obj_along c e .val r
  refine ⟨B,i,a,r.along c e,?_,?_,rfl,by rw [E]⟩
  all_goals dsimp only [B,SFT.baseChange]; infer_instance

@[expose] public def FilteredClaim : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : Type) [DecidableEq n] [Fintype n]
    (X : Sys K n), X.IsDeRham → FullFiltered X

public theorem claims [FrameRule.Reduction] [Geo.Mixed]
    [StructureTheory] [Chevalley] [TangentTheory] (hf : FilteredClaim)
    (g : G.Final (Geometric pp) tateSys) : Claims pp := by
  intro K _
  have s : FrobSetting (Geometric pp) tateSys (sysRule pp K).PairGen pPhi := {
    basic := g.toBasic
    comparison := g.comparisonAll
    generates := (sysRule_natural pp (nf_le_qbar K)).pairGen_generate (nf_le_qbar K)
    geometry := g.toGeometry
    trace := g.traceAgreement
    unramified := g.goodEtale
  }
  exact {
    adequacy := s.base.adequacy
    tate := g.base g.tate _
    extension := fun h _ _ hu => hu.mono h
    fields := s.base.fields
    simple := s.simple (witnesses K) fun hx => (g.weights _ hx).weights
    coeff := fun _ _ => s.base.toContext.coeff (fun hx => g.goodEtale _ hx)
      (fun hx => g.deRham _ hx) (fun hx => hf _ _ _ (g.deRham _ hx))
      (fun hx => g.crystalline _ hx) (fun hx => g.traceAgreement _ hx)
    parameter := s.parameters
  }

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
