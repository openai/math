module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayAPI
public import OAI.NumberTheory.Langlands.FRep.Weights
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.PureElement
import OAI.LinearAlgebra.Langlands.SemisimpleBaseChange
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.TateBasic

/-!
# Normalization for joint geometric representations (Z:joint)

Uses good-place purity and semisimplicity, through `BlockPurity` (also
used later in Z:symmetric).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LinearAlgebra.Langlands

open LAG Filter
open scoped EndTopology

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (ι : QpBar p ≃+* ℂ)

/-- Semisimplicity and eigenvalue sizes at one place. -/
structure FrobInfo (X : FRep (QpBar p) (AbsGal F)) (w : ℤ) (v : FinPlace F) : Prop where
  ss : Module.End.IsSemisimple (X.ρ v.aFrob)
  norm : ∀ z ∈ X.aFrobRoots v, ‖ι z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2)

/-- Separator: what we need of Z:main. -/
class BlockPurity [PeriodRings] : Prop where
  simple {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Simple →
      X.arithWeight = (⌊X.arithWeight⌋ : ℚ) ∧
      ∀ v, X.Good v → FrobInfo ι X ⌊X.arithWeight⌋ v


section
variable {ι} {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {w : ℤ}

theorem hasWeight_of_info (h : ∀ᶠ v in cofinite, FrobInfo ι X w v) :
    X.HasWeight ι (-w) := by
  rw [FRep.hasWeight_iff_arithmetic]
  simp only [Int.cast_neg, neg_neg]
  exact h.mono (fun _ => FrobInfo.norm)

theorem FrobInfo.map_ss (h : FrobInfo ι X w v) :
    Module.End.IsSemisimple ((X.map ι.toRingHom).ρ v.aFrob) := by
  let := ι.toRingHom.toAlgebra
  exact (isSemisimple_baseChange_iff (l := ℂ)).mpr h.ss

theorem FrobInfo.map_norm (h : FrobInfo ι X w v) :
    ∀ z ∈ (X.map ι.toRingHom).roots v.aFrob, ‖z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [FRep.roots_map]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  exact h.norm _ hy

theorem tate_info (hv : v.p.val ≠ p) :
    FrobInfo ι (FRep.tateLine F p 1) 2 v where
  ss := Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id
  norm := by
    rw [FRep.tateLine, FRep.aFrobRoots, FRep.roots_line, cycloPow, v.cycloPowOver_aFrob hv]
    norm_num

end

variable {I : Type} {X : I → FRep (QpBar p) (AbsGal F)}

omit [NumberField F] in
/-- The distinguished character agrees with the compared cyclotomic. -/
theorem ν_compared (g : AbsGal F) :
    (ν (compared ι X) none (rep (compared ι X) g)).val = ι (cycloPow F p 1 g) := by
  rw [ν_rep, compared, withTate, FRep.tateLine, FRep.det_map, FRep.det_line]
  rfl

variable [PeriodRings] (hg : ∀ i, (X i).Geometric) (hs : ∀ i, (X i).Simple)

include hg

theorem commonGood_cofinite [Finite I] : commonGood X ∈ cofinite := by
  change ∀ᶠ v in cofinite, _ ∧ _
  refine Eventually.and ?_ (eventually_all.mpr (fun i => (hg i).finitelyRamified))
  rw [eventually_cofinite]
  refine ((PNT.overPrimes F).finite p).subset (fun v hv => ?_)
  exact (not_ne_iff.mp hv).le

variable [BlockPurity]
include hs

theorem withTate_info {v : FinPlace F} (hv : v ∈ commonGood X) :
    ∀ i, FrobInfo ι (withTate X i) (weights X i) v
  | none => tate_info hv.1
  | some i => (BlockPurity.simple ι (hg i) (hs i)).2 v ⟨hv.1, hv.2 i⟩

theorem withTate_hasWeight [Finite I] (i : Option I) :
    (withTate X i).HasWeight ι (-weights X i) :=
  hasWeight_of_info ((eventually_mem_set.mpr (commonGood_cofinite hg)).mono
    fun _ hv => withTate_info ι hg hs hv i)

theorem pureAt_compared {v : FinPlace F} (hv : v ∈ commonGood X) :
    PureAt (compared ι X) (weights X) none v.q v.aFrob where
  gt_one := by exact_mod_cast v.one_lt_q
  ss i := (withTate_info ι hg hs hv i).map_ss
  norm i := (withTate_info ι hg hs hv i).map_norm
  det := by
    rw [← ν_rep, ν_compared, cycloPow, v.cycloPowOver_aFrob hv.1]
    simp

theorem centered_compared [Finite I] : Centered (compared ι X) (weights X) none where
  simple i := by
    apply FRep.Simple.map
    cases i with
    | none => exact FRep.simple_line _
    | some i => exact hs i
  dim := by simp [compared, withTate]
  weight := rfl
  central := by
    obtain ⟨v, hv⟩ := (eventually_mem_set.mpr (commonGood_cofinite hg)).exists
    exact (pureAt_compared ι hg hs hv).central

omit hg hs

theorem prove_jointNormalization [CompactAPI] : JointNormalization := by
  intro E _ _ l _ J _ σ Y hg hs
  have hc := centered_compared σ hg hs
  refine ⟨(fun j => (BlockPurity.simple σ (hg j) (hs j)).1), commonGood_cofinite hg, hc,
    (fun _ => pureAt_compared σ hg hs), hc.exists_maximal, fun K hK => ?_⟩
  have hf := hc.form hK
  exact ⟨hf, (fun _ hv => hc.exists_rep hf (pureAt_compared σ hg hs hv)),
    fun _ _ _ _ => Represents.unique hf⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
