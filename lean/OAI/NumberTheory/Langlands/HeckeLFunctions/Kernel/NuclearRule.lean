module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.UnaryL1
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.SmoothRule
import OAI.NumberTheory.Langlands.Schatten.TC

/-!
# Regularized substitutions on nuclear graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (H : Harmonic K)

def nuclearGraphs : Submodule ℂ C_c(TimeGroup K, ℂ) where
  carrier := {b | Schatten.IsTraceClass (graphOp H b)}
  zero_mem' := by simp
  add_mem' h k := by
    rw [Set.mem_ofPred_eq,map_add]
    exact Schatten.IsTraceClass.add h k
  smul_mem' c _ h := by
    rw [Set.mem_ofPred_eq,map_smul]
    exact Schatten.IsTraceClass.smul h _

/-- Analytic part of the nuclear trace formula, apart from the bound. -/
structure Paid : Prop where
  ae {b} : b ∈ nuclearGraphs H → ∀ᵐ x ∂placeMeasure K, OK x b
  int {b} : b ∈ nuclearGraphs H → Integrable (fun x => bar x b) (placeMeasure K)
  trace {b} : b ∈ nuclearGraphs H → H.graphSTr b = ∫ x, bar x b ∂placeMeasure K

variable {H}

namespace Paid

variable (p : Paid H)

def collapse : nuclearGraphs H →ₗ[ℂ] VertexL1 K :=
  packL1 (K := K) (A := nuclearGraphs H) (fun b x => bar x b.val) (fun b => p.int (b := b.val) b.prop)
    (fun b c => by
      filter_upwards [p.ae b.prop,p.ae c.prop] with x h k
      exact h.regular.bar_add k.regular)
    (fun c b => by
      filter_upwards [p.ae b.prop] with x h
      exact h.regular.bar_csmul c)


lemma collapse_ae (b) :
    p.collapse b =ᵐ[placeMeasure K] (fun x => bar x b.val) :=
  (p.int b.prop).coeFn_toL1

lemma collapse_degree (b) : H.graphSTr b.val = degL1 K (p.collapse b) :=
  (p.trace b.prop).trans (integral_congr_ae (p.collapse_ae b).symm)

end Paid

variable [(land K).DivPull]

lemma Geometry.swing_nuclear (g : Geometry H) (r s) {b} (hb : b ∈ nuclearGraphs H) :
    swing r s b ∈ nuclearGraphs H := by
  obtain ⟨w,hw⟩ := (H.exists_kernelGraph_iff g.mixed _).2 hb
  exact (H.exists_kernelGraph_iff g.mixed _).1 ⟨_,g.move_swing hw r s⟩

lemma Geometry.check_nuclear (g : Geometry H) {b} (hb : b ∈ nuclearGraphs H) :
    checkGraph b ∈ nuclearGraphs H := by
  obtain ⟨w,hw⟩ := (H.exists_kernelGraph_iff g.mixed _).2 hb
  exact (H.exists_kernelGraph_iff g.mixed _).1 ⟨_,g.move_checkGraph hw⟩

def nuclearRule (g : Geometry H) (p : Paid H) :
    SubRule (TimeGroup K) (VertexL1 K) (nuclearGraphs H) where
  unary := turnL1
  both r s := (swing r s).restrict (fun _ => g.swing_nuclear r s)
  swap := checkGraph.restrict (fun _ => g.check_nuclear)
  collapse := p.collapse


variable (g : Geometry H) (p : Paid H)

lemma nuclear_fits :
    FitsProfiles (toVertexL1 K) (degL1 K) (nuclearRule g p) where
  injective := toVertexL1_inj
  degree := toVertexL1_degree
  turn := turnL1_cc
  both _ _ _ := rfl
  swap _ := rfl
  transverse b hb u hu := by
    have he : b.val 1 = 0 := by
      by_contra h; exact hb (subset_tsupport _ h)
    change p.collapse b = _
    apply Lp.ext
    refine (p.collapse_ae b).trans (Filter.EventuallyEq.trans ?_ (toVertexL1_ae u).symm)
    exact Filter.Eventually.of_forall fun x => (bar_vanish _ he).trans (hu x).symm

lemma nuclear_laws : (nuclearRule g p).Laws := by
  apply (nuclear_fits g p).laws turnL1_one turnL1_mul
  · intro b
    apply Lp.ext
    refine (p.collapse_ae _).trans (Filter.EventuallyEq.trans ?_ (p.collapse_ae b).symm)
    exact Filter.Eventually.of_forall fun x => bar_reverse x b.val
  · intro r b
    apply Lp.ext
    refine (p.collapse_ae _).trans (Filter.EventuallyEq.trans ?_ (turnL1_ae r (p.collapse b)).symm)
    filter_upwards [(p.collapse_ae b).comp_tendsto (tendsto_smul_ae r)] with x e
    exact (bar_both x r b.val).trans (congrArg (scale r • ·) e.symm)

theorem nuclear_works [Nontrivial H] :
    Works (toVertexL1 K) (degL1 K) (nuclearRule g p) H :=
  (nuclear_fits g p).works g (nuclear_laws g p) {
    degree := turnL1_degree
    nuclear := fun b => b.prop
    diagonal := p.collapse_degree
  }


end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

section

variable {A D B E : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup E] [Module ℂ E]
    (j : D →ₗ[ℂ] E) (i : A →ₗ[ℂ] B)
    {m n : ℕ}

namespace Profiles

def map : Profiles D A n →ₗ[ℂ] Profiles E B n where
  toFun f := (fun x => j (f.1 x), fun p => i (f.2 p))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma map_vertex (x : Fin n) (d) : map j i (vertex x d) = vertex x (j d) := by
  apply Prod.ext
  · funext t
    change j ((vertex (A := A) x d).1 t) = _
    by_cases e : t = x <;> simp [vertex,e]
  · funext p; change i 0 = 0; rw [map_zero]

lemma map_edge (p : PairIdx n) (b) : map j i (edge p b) = edge p (i b) := by
  apply Prod.ext
  · funext x; change j 0 = 0; rw [map_zero]
  · funext q
    change i ((edge (D := D) p b).2 q) = _
    by_cases e : q = p <;> simp [edge,e]

end Profiles


variable {Z : Type} [Group Z] (R : SubRule Z D A) (S : SubRule Z E B)
open Profiles _root_.CategoryTheory FundamentalCurve.Context

structure ExtendsRule : Prop where
  unary (r x) : S.unary r (j x) = j (R.unary r x)
  both (r s b) : S.both r s (i b) = i (R.both r s b)
  swap b : S.swap (i b) = i (R.swap b)
  collapse b : S.collapse (i b) = j (R.collapse b)

variable {j i R S} (h : ExtendsRule j i R S)
include h

omit [Group Z] in
lemma ExtendsRule.ordered (x y : Fin n) (b) :
    S.ordered x y (i b) = map j i (R.ordered x y b) := by
  rcases lt_trichotomy x y with e|rfl|e
  · rw [S.ordered_lt e, R.ordered_lt e, map_edge]
  · rw [S.ordered_self, R.ordered_self, map_vertex, h.collapse]
  · rw [S.ordered_gt e, R.ordered_gt e, map_edge, h.swap]

theorem ExtendsRule.pull (s : free Z m ⟶ free Z n) (f) :
    S.pull s (map j i f) = map j i (R.pull s f) := by
  suffices (S.pull s).comp (map j i) = (map j i).comp (R.pull s)
    from DFunLike.congr_fun this f
  apply ext_linear
  · intro x d
    simp only [LinearMap.comp_apply, map_vertex, SubRule.pull_vertex, h.unary]
  · intro p b
    simp only [LinearMap.comp_apply, map_edge, SubRule.pull_edge,h.both,h.ordered]

end


open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K]
  {H : Harmonic K} (c : Calibration H)

def includeSmooth (c : Calibration H) : smoothGraphs K →ₗ[ℂ] nuclearGraphs H :=
  Submodule.inclusion (fun _ hb => c.smooth hb)

theorem nuclear_extends [(land K).DivPull] (g : Geometry H) (p : Paid H) :
    ExtendsRule (toVertexL1 K) (includeSmooth c) (smoothRule K) (nuclearRule g p) where
  unary := turnL1_cc
  both _ _ _ := Subtype.ext rfl
  swap _ := Subtype.ext rfl
  collapse b := by
    apply Lp.ext
    exact (p.collapse_ae (includeSmooth c b)).trans
      (toVertexL1_ae ((smoothRule K).collapse b)).symm

lemma lift_include {P : Permission (TimeGroup K)}
    {f : Profiles C_c(PlacePt K, ℂ) (smoothGraphs K) P.n}
    {v : P.DvsC (PlacePt K)} (h : Lift LinearMap.id v f) :
    Lift (toVertexL1 K) v (Profiles.map (toVertexL1 K) (includeSmooth c) f) where
  vertex i := congrArg (toVertexL1 K) (h.vertex i)
  edge p := h.edge p

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
