module

public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.BundleLinearEquiv
public import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Alternating.Pullback
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative

namespace OAI

/-!
# Alternating bundles

Smooth bundle operations needed for differential forms. No connection data.
-/

public section
noncomputable section

open Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X Y E F U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [Space X]
  [TopologicalSpace Y] [Space Y]
  {p q : ℕ} {n : ℕ∞} {s : Set X} {x : X}

section SW

variable {a : X → Alternating E V p}

@[jet] lemma SmoothWithin.alt_pull {f : X → F →L[ℝ] E} (hf : SmoothWithin n f s x) (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => Alternating.pull (f y) (a y)) s x :=
  hf.post₂_cd ha Alternating.pull Alternating.contDiff_pull

@[jet] lemma SmoothWithin.alt_pullL {f : X → F →L[ℝ] E} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => Alternating.pullL (n := p) (V := V) (f y)) s x :=
  hf.post_cd Alternating.pullL Alternating.contDiff_pullL

@[jet] lemma SmoothWithin.alt_map {f : X → V →L[ℝ] W} (hf : SmoothWithin n f s x) (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => Alternating.map (f y) (a y)) s x :=
  (hf.clm (Alternating.mapL (E := E) (n := p))).clm_apply ha

@[jet] lemma SmoothWithin.alt_mapL {f : X → V →L[ℝ] W} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => Alternating.mapL (E := E) (n := p) (f y)) s x :=
  hf.clm (Alternating.mapL (E := E) (n := p))

@[jet] lemma SmoothWithin.alt_contract {v : X → E} {a : X → Alternating E V (p+1)} (hv : SmoothWithin n v s x)
    (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => Alternating.contract (v y) (a y)) s x :=
  (hv.clm (Alternating.contractL (V := V) (n := p))).clm_apply ha

@[jet] lemma SmoothWithin.alt_castDegree (ha : SmoothWithin n a s x) (h : p = q) :
    SmoothWithin n (fun y => Alternating.castDegree h (a y)) s x := by cases h; exact ha

@[jet] lemma SmoothWithin.alt_of0 {v : X → V} (hv : SmoothWithin n v s x) :
    SmoothWithin n (fun y => Alternating.of0 (E := E) (v y)) s x :=
  hv.clm (Alternating.equiv0 (E := E)).toContinuousLinearEquiv.toContinuousLinearMap

@[jet] lemma SmoothWithin.alt_to0 {a : X → Alternating E V 0} (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => Alternating.to0 (a y)) s x :=
  ha.clm Alternating.equiv0.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[jet] lemma SmoothWithin.alt_of1 {v : X → E →L[ℝ] V} (hv : SmoothWithin n v s x) :
    SmoothWithin n (fun y => Alternating.of1 (v y)) s x :=
  hv.clm Alternating.equiv1.toContinuousLinearEquiv.toContinuousLinearMap

@[jet] lemma SmoothWithin.alt_to1 {a : X → Alternating E V 1} (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => Alternating.to1 (a y)) s x :=
  ha.clm Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap

@[jet] lemma SmoothWithin.alt_frame {g : X → E ≃L[ℝ] F} {h : X → V ≃L[ℝ] W}
    (hg : SmoothWithin n g s x) (hh : SmoothWithin n h s x) :
    SmoothWithin n (fun y => Alternating.frame (n := p) (g y) (h y)) s x :=
  smoothWithin_cle_iff_pair.mpr
    ⟨hh.cle_coe.alt_mapL.clm_comp hg.cle_symm.cle_coe.alt_pullL,
      hh.cle_symm.cle_coe.alt_mapL.clm_comp hg.cle_coe.alt_pullL⟩

@[jet] lemma SmoothWithin.alt_apply {v : X → Fin p → E} (ha : SmoothWithin n a s x) (hv : SmoothWithin n v s x) :
    SmoothWithin n (fun y => a y (v y)) s x := by
  induction p with
  | zero =>
    exact ha.alt_to0.congr_of_insert (fun _ _ => Alternating.apply_eq_to0 ..)
  | succ p ih =>
    have ht : SmoothWithin n (fun y (i : Fin p) => v y i.succ) s x := .pi fun _ => hv.apply _
    exact (ih ((hv.apply 0).alt_contract ha) ht).congr_of_insert (fun _ _ => Alternating.apply_eq_contract ..)

private lemma smoothWithin_clm_of_apply [FiniteDimensional ℝ E] {f : X → E →L[ℝ] V}
    (h : ∀ v, SmoothWithin n (fun y => f y v) s x) : SmoothWithin n f s x := by
  let b := Module.finBasis ℝ E
  let L i := ContinuousLinearMap.smulRightL ℝ E V (b.coord i).toContinuousLinearMap
  have hs : SmoothWithin n (fun y => ∑ i, L i (f y (b i))) s x :=
    SmoothWithin.sum (f := fun i y => L i (f y (b i))) fun i _ => (h _).clm _
  refine hs.congr_of_insert (fun y _ => ?_)
  ext v
  rw [sum_apply]
  conv_lhs => rw [← b.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

open ContinuousAlternatingMap in
lemma smoothWithin_alt_iff_test [FiniteDimensional ℝ E] :
    SmoothWithin n a s x ↔ ∀ v, SmoothWithin n (fun y => a y v) s x := by
  refine ⟨fun ha v => ha.alt_apply smoothWithin_const, ?_⟩
  induction p with
  | zero =>
    intro h
    exact (h 0).alt_of0.congr_of_insert fun _ _ =>
      ContinuousAlternatingMap.ext fun _ => congrArg _ (Subsingleton.elim ..)
  | succ p ih =>
    intro h
    have h' : SmoothWithin n (fun y => (a y).curryLeft) s x :=
      smoothWithin_clm_of_apply fun v => ih (a := fun y => Alternating.contract v (a y)) (fun _ => h _)
    have hu := h'.clm (alternatizeUncurryFinCLM ℝ E V)
    refine (hu.const_smul ((p : ℝ) + 1)⁻¹).congr_of_insert (fun y _ => ?_)
    rw [alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_curryLeft,
        ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    exact (inv_smul_smul₀ (by positivity) _).symm

end SW

namespace Bundle

variable {P : VectorBundle X E} {Q : VectorBundle X V}

omit [TopologicalSpace X] [Space X] in
@[simp] lemma frame_alternatingTensors (P : VectorBundle X E) (Q : VectorBundle X V) (p : ℕ) (x y : X) :
    (P.alternatingTensors Q p).frame x y = Alternating.frame (P.frame x y) (Q.frame x y) := rfl

omit [TopologicalSpace X] [Space X] in
@[simp] lemma alternatingTensors_one_one (p : ℕ) :
    (1 : VectorBundle X E).alternatingTensors (1 : VectorBundle X V) p = 1 := rfl

lemma SmoothFrameWithin.alternatingTensors_frame {g : X → E ≃L[ℝ] E} {h : X → V ≃L[ℝ] V}
    (hg : P.SmoothFrameWithin n g s x) (hh : Q.SmoothFrameWithin n h s x) (p : ℕ) :
    (P.alternatingTensors Q p).SmoothFrameWithin n (fun y => Alternating.frame (g y) (h y)) s x := by
  unfold SmoothFrameWithin at *
  simp only [frame_alternatingTensors, ← Alternating.frame_inv, ← Alternating.frame_mul]
  exact hg.alt_frame hh

lemma RegularWithin.alternatingTensors (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x)
    (p : ℕ) :
    (P.alternatingTensors Q p).RegularWithin n s x := by
  refine ⟨by simp [hP.1, hQ.1], ?_⟩
  filter_upwards [hP.2, hQ.2] with y hp hq
  exact ⟨by simp [hp.1, hq.1], hp.2.alternatingTensors_frame hq.2 p⟩

lemma RegularOn.alternatingTensors (hP : P.RegularOn n s) (hQ : Q.RegularOn n s) (p : ℕ) :
    (P.alternatingTensors Q p).RegularOn n s :=
  fun x hx => (hP x hx).alternatingTensors (hQ x hx) p

lemma Regular.alternatingTensors (hP : P.Regular n) (hQ : Q.Regular n) (p : ℕ) :
    (P.alternatingTensors Q p).Regular n :=
  fun x => RegularWithin.alternatingTensors (hP x) (hQ x) p

variable {a : X → Alternating E V p}

lemma smoothSectionWithin_alternatingTensors_iff :
    (P.alternatingTensors Q p).SmoothSectionWithin n a s x ↔
      SmoothWithin n (fun y => Alternating.map (Q.frame x y).symm.toContinuousLinearMap
        (Alternating.pull (P.frame x y).toContinuousLinearMap (a y))) s x := .rfl

lemma smoothSectionWithin_alternatingTensors_one_iff :
    (P.alternatingTensors (1 : VectorBundle X V) p).SmoothSectionWithin n a s x ↔
      SmoothWithin n (fun y => Alternating.pull (P.frame x y).toContinuousLinearMap (a y)) s x := .rfl

lemma SmoothSectionWithin.alternatingTensors_pull {S : VectorBundle X F} {f : X → F →L[ℝ] E}
    (hf : (S.hom P).SmoothSectionWithin n f s x) (ha : (P.alternatingTensors Q p).SmoothSectionWithin n a s x) :
    (S.alternatingTensors Q p).SmoothSectionWithin n (fun y => Alternating.pull (f y) (a y)) s x := by
  unfold SmoothSectionWithin at *
  refine (hf.alt_pull ha).congr_of_insert (fun y _ => ?_)
  ext v
  simp

@[jet] lemma SmoothSectionWithin.alternatingTensors_pullL {S : VectorBundle X F} {f : X → F →L[ℝ] E}
    (hf : (S.hom P).SmoothSectionWithin n f s x) (Q : VectorBundle X V) (p : ℕ) :
    ((P.alternatingTensors Q p).hom (S.alternatingTensors Q p)).SmoothSectionWithin n (fun y => Alternating.pullL (f y)) s x := by
  unfold SmoothSectionWithin at *
  refine (hf.alt_pullL (p := p) (V := V)).congr_of_insert (fun y _ => ?_)
  ext b v
  simp

lemma SmoothSectionWithin.alternatingTensors_map {R : VectorBundle X W} {f : X → V →L[ℝ] W}
    (hf : (Q.hom R).SmoothSectionWithin n f s x) (ha : (P.alternatingTensors Q p).SmoothSectionWithin n a s x) :
    (P.alternatingTensors R p).SmoothSectionWithin n (fun y => Alternating.map (f y) (a y)) s x := by
  unfold SmoothSectionWithin at *
  refine (hf.alt_map ha).congr_of_insert (fun y _ => ?_)
  ext v
  simp

@[jet] lemma SmoothSectionWithin.alternatingTensors_mapL {R : VectorBundle X W} {f : X → V →L[ℝ] W}
    (hf : (Q.hom R).SmoothSectionWithin n f s x) (P : VectorBundle X E) (p : ℕ) :
    ((P.alternatingTensors Q p).hom (P.alternatingTensors R p)).SmoothSectionWithin n (fun y => Alternating.mapL (f y)) s x := by
  unfold SmoothSectionWithin at *
  refine (hf.alt_mapL (p := p) (E := E)).congr_of_insert (fun y _ => ?_)
  ext b v
  simp

@[jet] lemma SmoothSectionWithin.alternatingTensors_map_one {f : X → V →L[ℝ] W}
    (ha : (P.alternatingTensors 1 p).SmoothSectionWithin n a s x) (hf : SmoothWithin n f s x) :
    (P.alternatingTensors 1 p).SmoothSectionWithin n (fun y => Alternating.map (f y) (a y)) s x :=
  SmoothSectionWithin.alternatingTensors_map (Q := 1) (R := 1) hf ha

@[jet] lemma SmoothSectionWithin.alternatingTensors_contract {a : X → Alternating E V (p+1)} {v : X → E}
    (hv : P.SmoothSectionWithin n v s x) (ha : (P.alternatingTensors Q (p+1)).SmoothSectionWithin n a s x) :
    (P.alternatingTensors Q p).SmoothSectionWithin n (fun y => Alternating.contract (v y) (a y)) s x := by
  unfold SmoothSectionWithin at hv
  rw [smoothSectionWithin_alternatingTensors_iff] at ha ⊢
  refine (hv.alt_contract ha).congr_of_insert (fun y _ => ?_)
  rw [Alternating.contract_map, Alternating.contract_pull]
  simp

lemma SmoothSectionWithin.alternatingTensors_apply {v : X → Fin p → E}
    (ha : (P.alternatingTensors Q p).SmoothSectionWithin n a s x) (hv : ∀ i, P.SmoothSectionWithin n (fun y => v y i) s x) :
    Q.SmoothSectionWithin n (fun y => a y (v y)) s x := by
  have hv' : SmoothWithin n (fun y i => (P.frame x y).symm (v y i)) s x := .pi hv
  unfold SmoothSectionWithin at ha ⊢
  refine (ha.alt_apply hv').congr_of_insert (fun y _ => ?_)
  simp

lemma smoothSectionWithin_alternatingTensors_iff_test [FiniteDimensional ℝ E] :
    (P.alternatingTensors Q p).SmoothSectionWithin n a s x ↔
      ∀ v : Fin p → E, Q.SmoothSectionWithin n (fun y => a y (fun i => P.frame x y (v i))) s x := by
  unfold SmoothSectionWithin
  rw [smoothWithin_alt_iff_test]
  rfl

@[jet] lemma SmoothSectionWithin.alternatingTensors_of0 {v : X → V}
    (hv : Q.SmoothSectionWithin n v s x) (P : VectorBundle X E) :
    (P.alternatingTensors Q 0).SmoothSectionWithin n (fun y => Alternating.of0 (v y)) s x := by
  unfold SmoothSectionWithin at hv
  exact hv.alt_of0 (E := E)

lemma SmoothSectionWithin.alternatingTensors_to0 {a : X → Alternating E V 0}
    (ha : (P.alternatingTensors Q 0).SmoothSectionWithin n a s x) :
    Q.SmoothSectionWithin n (fun y => Alternating.to0 (a y)) s x := by
  rw [smoothSectionWithin_alternatingTensors_iff] at ha
  simpa only [SmoothSectionWithin, Alternating.to0_map, Alternating.to0_pull] using! ha.alt_to0

lemma smoothSectionWithin_alternatingTensors_of0_iff {v : X → V} :
    (P.alternatingTensors Q 0).SmoothSectionWithin n (fun y => Alternating.of0 (v y)) s x ↔ Q.SmoothSectionWithin n v s x :=
  ⟨fun h => h.alternatingTensors_to0, fun h => h.alternatingTensors_of0 P⟩

@[jet] lemma SmoothSectionWithin.alternatingTensors_of1 {v : X → E →L[ℝ] V} (hv : (P.hom Q).SmoothSectionWithin n v s x) :
    (P.alternatingTensors Q 1).SmoothSectionWithin n (fun y => Alternating.of1 (v y)) s x := by
  unfold SmoothSectionWithin at hv
  exact hv.alt_of1

@[jet] lemma SmoothSectionWithin.alternatingTensors_to1 {a : X → Alternating E V 1} (ha : (P.alternatingTensors Q 1).SmoothSectionWithin n a s x) :
    (P.hom Q).SmoothSectionWithin n (fun y => Alternating.to1 (a y)) s x := by
  unfold SmoothSectionWithin at ha
  exact ha.alt_to1

lemma smoothSectionWithin_alternatingTensors_of1_iff {v : X → E →L[ℝ] V} :
    (P.alternatingTensors Q 1).SmoothSectionWithin n (fun y => Alternating.of1 (v y)) s x ↔ (P.hom Q).SmoothSectionWithin n v s x :=
  ⟨fun h => h.alternatingTensors_to1, fun h => h.alternatingTensors_of1⟩

@[jet] lemma SmoothSectionWithin.alternatingTensors_castDegree (ha : (P.alternatingTensors Q p).SmoothSectionWithin n a s x) (h : p = q) :
    (P.alternatingTensors Q q).SmoothSectionWithin n (fun y => Alternating.castDegree h (a y)) s x := by cases h; exact ha

lemma SmoothFrameWithin.smoothSectionWithin_alternatingTensors_iff {g : X → V ≃L[ℝ] V}
    (hg : Q.SmoothFrameWithin n g s x) :
    (P.alternatingTensors Q p).SmoothSectionWithin n a s x ↔
      (P.alternatingTensors 1 p).SmoothSectionWithin n (fun y => Alternating.map (g y).symm.toContinuousLinearMap (a y)) s x := by
  rw [Bundle.smoothSectionWithin_alternatingTensors_iff, smoothSectionWithin_alternatingTensors_one_iff]
  change SmoothWithin n (fun y => (g y).trans (Q.frame x y).symm) s x at hg
  constructor <;> intro h
  · refine (hg.cle_symm.cle_coe.alt_map h).congr_of_insert (fun y _ => ?_)
    ext v
    simp
  · refine (hg.cle_coe.alt_map h).congr_of_insert (fun y _ => ?_)
    ext v
    simp

lemma smoothSectionWithin_alternatingTensors_frame_iff :
    (P.alternatingTensors Q p).SmoothSectionWithin n a s x ↔
      (P.alternatingTensors 1 p).SmoothSectionWithin n (fun y => Alternating.map (Q.frame x y).symm.toContinuousLinearMap (a y)) s x := .rfl

end Bundle

end Yamabe.Manifolds

end

end

end OAI
