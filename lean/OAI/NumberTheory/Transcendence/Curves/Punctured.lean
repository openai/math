module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import OAI.NumberTheory.Transcendence.Curves.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

public section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/
namespace πpath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

@[induction_eliminator]
protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p

@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl

@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p with
  | mk p => exact congrArg mk p.symm_symm

@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p with
  | mk p =>
    induction q with
    | mk q => exact congrArg mk (Path.trans_symm p q)

@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]

@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl

@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p with
  | mk p => rfl

@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p with
  | mk p =>
    induction q with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)

@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p with
  | mk p => rfl

lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp

lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp

lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h

lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h

end πpath

/-! ## Segment homotopies and paths -/
@[expose] section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

/-- A straight-line homotopy. -/
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]

lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts

lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p with | mk p =>
    induction q with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)

/-- A segment path in the subspace. -/
def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- Path class of a segment. -/
def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)

variable {x y z : s}

lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl

lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b

@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl

lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)

lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl

lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]

lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp

lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩

lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub

lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)

end segments

/-! ## Punctured line -/
variable (A : Finset ℂ)

lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)

instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)

instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace

open Classical in
/-- Include as a point of the punctured plane;
arbitrary value on the deleted points. -/
def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty

variable {A}

lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dite_eq_left h

lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]

@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop

lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)

lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]

lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le

lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU

/-! ## Direct paths -/

private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)

open Classical in
/-- The direct path class in `U A`: given by the straight segment if
that lies in `U A`; otherwise, an arbitrary choice respecting symmetry. -/
def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)

variable {x y z : U A}

lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dite_eq_left h

@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop

lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dite_eq_right h, dite_eq_right (by rwa [segment_symm])]
    simp

lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz

lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h

lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp

lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)

lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)

lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)

lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz

lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz

/-- Moving both endpoints. -/
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm

end OAI.NumberTheory.Transcendence.Curves
