module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

/-!
# Absolute irreducibility, trace Gram matrices and frames

Over a local ring, the span-is-full criterion for absolute irreducibility can be
detected by a unit trace Gram determinant, hence transported entirely using traces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Matrix

namespace GR
open Function
open Module

variable {A B K G : Type*} [CommRing A] [CommRing B] [Field K] [Monoid G]

abbrev Ix := Fin 2 × Fin 2

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

lemma AbsIrr.mem {ρ : GR G A} (hr : ρ.AbsIrr) (m : Mat A) :
    m ∈ Submodule.span A (Set.range (fun g ↦ (ρ g).val)) :=
  hr.ge (Submodule.mem_top)

@[elab_as_elim]
lemma AbsIrr.induction {ρ : GR G A} (hr : ρ.AbsIrr) {P : Mat A → Prop} (m : Mat A)
    (rep : ∀ g, P (ρ g).val) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (a : A) x, P x → P (a • x)) :
    P m :=
  Submodule.span_induction (p := fun x _ ↦ P x)
    (by rintro _ ⟨g,rfl⟩; exact rep g) zero (fun x y _ _ ↦ add x y)
    (fun a x _ ↦ smul a x) (hr.mem m)

lemma AbsIrr.map {ρ : GR G A} (hr : ρ.AbsIrr) (f : A →+* B) :
    (ρ.map f).AbsIrr := by
  let s := Submodule.span B (Set.range fun g => (ρ.map f g).val)
  have hs (x : Mat A) : f.mapMatrix x ∈ s := by
    induction x using hr.induction with
    | rep g => exact Submodule.subset_span ⟨g,rfl⟩
    | zero => rw [map_zero]; exact s.zero_mem
    | add x y hx hy => rw [map_add]; exact s.add_mem hx hy
    | smul a x hx =>
      have : f.mapMatrix (a • x) = f a • f.mapMatrix x :=
        Matrix.ext fun i j ↦ map_mul f a (x i j)
      rw [this]
      exact s.smul_mem _ hx
  refine top_unique fun m _ ↦ Matrix.induction_on' m s.zero_mem (fun _ _ ↦ s.add_mem) ?_
  intro i j a
  have := s.smul_mem a (hs (single i j 1))
  rwa [RingHom.mapMatrix_apply, map_single, map_one, smul_single, smul_eq_mul, mul_one] at this

private lemma trace_ext_span {I : Type*} {v : I → Mat A}
    (hv : Submodule.span A (Set.range v) = ⊤)
    {x y : Mat A} (h : ∀ i, trace (v i * x) = trace (v i * y)) :
    x = y := by
  have h' : ∀ m ∈ Submodule.span A (Set.range v), trace (m*x) = trace (m*y) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem _ hm => obtain ⟨i,rfl⟩ := hm; exact h i
    | zero => simp
    | add _ _ _ _ ih ik => simp only [add_mul, trace_add, ih, ik]
    | smul _ _ _ ih => simp only [smul_mul_assoc, trace_smul, ih]
  refine Matrix.ext fun i j ↦ ?_
  simpa only [trace_single_mul, one_smul] using h' (single j i 1) (hv.ge Submodule.mem_top)

lemma AbsIrr.trace_ext {ρ : GR G A} (hr : ρ.AbsIrr) {x y : Mat A}
    (h : ∀ g, trace ((ρ g).val*x) = trace ((ρ g).val*y)) : x = y :=
  trace_ext_span hr h

lemma AbsIrr.eq {ρ : GR G A} (hr : ρ.AbsIrr) {a b : G}
    (h : ∀ g, ρ.tr (g*a) = ρ.tr (g*b)) : ρ a = ρ b :=
  Units.ext (hr.trace_ext (by simpa only [tr, map_mul, Units.val_mul] using h))

/-- Gram matrix of the trace pairing on a tuple. -/
def gram (t : G → A) (g : Ix → G) : Matrix Ix Ix A :=
  Matrix.of fun i j ↦ t (g i * g j)

lemma gram_comp_det (t : G → A) (g : Ix → G) (f : A →+* B) :
    (gram (f ∘ t) g).det = f (gram t g).det :=
  (f.map_det _).symm

section
variable (ρ : GR G A) (g : Ix → G)

/-- A tuple witnessing absolute irreducibility. -/
def Frame : Prop := IsUnit (gram ρ.tr g).det

def probe : Mat A →ₗ[A] (Ix → A) where
  toFun m i := trace ((ρ (g i)).val * m)
  map_add' _ _ := funext fun _ ↦ by rw [mul_add, trace_add]; rfl
  map_smul' _ _ := funext fun _ ↦ by rw [mul_smul_comm, trace_smul]; rfl

lemma probe_apply (m : Mat A) (i : Ix) :
    ρ.probe g m i = trace ((ρ (g i)).val * m) := rfl

lemma probe_rep (x : G) :
    ρ.probe g (ρ x).val = fun i => ρ.tr (g i * x) := by
  funext i
  rw [tr, map_mul]
  rfl

def combine : (Ix → A) →ₗ[A] Mat A :=
  Fintype.linearCombination A fun i ↦ (ρ (g i)).val

lemma combine_apply (v : Ix → A) :
    ρ.combine g v = ∑ i, v i • (ρ (g i)).val :=
  Fintype.linearCombination_apply ..

lemma probe_combine (v : Ix → A) :
    ρ.probe g (ρ.combine g v) = (gram ρ.tr g).mulVec v := by
  simp_rw [combine_apply, map_sum, map_smul, probe_rep]
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

lemma gram_map_det (f : A →+* B) :
    (gram (ρ.map f).tr g).det = f (gram ρ.tr g).det := by
  rw [← gram_comp_det, show (ρ.map f).tr = f ∘ ρ.tr from funext (fun _ ↦ tr_map ..)]

lemma frame_map (f : A →+* B) [IsLocalHom f] :
    (ρ.map f).Frame g ↔ ρ.Frame g := by
  rw [Frame, Frame, gram_map_det, isUnit_map_iff]

end

namespace Frame

variable {ρ : GR G A} {g : Ix → G} (h : ρ.Frame g)
include h

lemma map (f : A →+* B) : (ρ.map f).Frame g := by
  rw [Frame, gram_map_det]
  exact IsUnit.map _ h

lemma surjective_probe : Surjective (ρ.probe g) :=
  fun v ↦ ⟨ρ.combine g ((gram ρ.tr g)⁻¹.mulVec v),
    by rw [probe_combine, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]⟩

lemma injective_probe : Injective (ρ.probe g) := by
  let e := (stdBasis A (Fin 2) (Fin 2)).equivFun.symm
  let f := e.toLinearMap ∘ₗ ρ.probe g
  have hf : Injective f := Module.End.injective_of_surjective A _ (e.surjective.comp h.surjective_probe)
  exact fun _ _ hxy ↦ hf (congrArg e hxy)

lemma combine_probe (m : Mat A) :
    ρ.combine g ((gram ρ.tr g)⁻¹.mulVec (ρ.probe g m)) = m :=
  h.injective_probe (by rw [probe_combine, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec])

lemma bijective_combine : Bijective (ρ.combine g) :=
  ⟨fun _ _ eq ↦ mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr h) (by
      rw [← probe_combine, ← probe_combine, eq]), fun m ↦ ⟨_, h.combine_probe m⟩⟩

lemma span : Submodule.span A (Set.range fun i ↦ (ρ (g i)).val) = ⊤ :=
  (Fintype.range_linearCombination ..).symm.trans (LinearMap.range_eq_top.mpr h.bijective_combine.2)

lemma absIrr : ρ.AbsIrr :=
  top_unique (h.span.ge.trans (Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)))

end Frame

lemma frame_of_span_field {ρ : GR G K} {g : Ix → G}
    (h : Submodule.span K (Set.range fun i ↦ (ρ (g i)).val) = ⊤) : ρ.Frame g := by
  have hc : Surjective (ρ.combine g) :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination ..).trans h)
  have hp : Surjective (ρ.probe g) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (stdBasis K (Fin 2) (Fin 2)).equivFun.finrank_eq).mp
      (fun _ _ he ↦ trace_ext_span h (congrFun he))
  rw [Frame, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit, ← funext (probe_combine ρ g)]
  exact hp.comp hc

private lemma AbsIrr.exists_frame_field {ρ : GR G K} (h : ρ.AbsIrr) : ∃ g, ρ.Frame g := by
  let b := Basis.ofSpan h.ge
  let b' := b.reindex (b.indexEquiv (stdBasis K (Fin 2) (Fin 2)))
  have hb (i : Ix) : ∃ x, (ρ x).val = b' i := by
    refine Basis.ofSpan_subset h.ge ?_
    rw [show b' i = b _ from b.reindex_apply _ i]
    exact ⟨_,rfl⟩
  choose g hg using hb
  exact ⟨g, frame_of_span_field (by rw [funext hg]; exact b'.span_eq)⟩

lemma AbsIrr.exists_frame [IsLocalRing A] {ρ : GR G A} (h : ρ.AbsIrr) :
    ∃ g, ρ.Frame g := by
  obtain ⟨g,hg⟩ := (h.map (IsLocalRing.residue _)).exists_frame_field
  exact ⟨g, (frame_map _ _ _).mp hg⟩

lemma absIrr_iff_exists_frame [IsLocalRing A] (ρ : GR G A) :
    ρ.AbsIrr ↔ ∃ g, ρ.Frame g :=
  ⟨AbsIrr.exists_frame, by rintro ⟨g,hg⟩; exact hg.absIrr⟩

lemma absIrr_map (ρ : GR G A) [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    (ρ.map f).AbsIrr ↔ ρ.AbsIrr := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  obtain ⟨g,hg⟩ := h.exists_frame
  exact ((frame_map _ _ _).mp hg).absIrr

lemma Frame.of_tr {ρ σ : GR G A} {g : Ix → G} (h : ρ.Frame g) (he : ρ.tr = σ.tr) :
    σ.Frame g := by
  rw [Frame, ← he]; exact h

lemma AbsIrr.of_tr [IsLocalRing A] {ρ σ : GR G A} (h : ρ.AbsIrr) (he : ρ.tr = σ.tr) :
    σ.AbsIrr := by
  obtain ⟨_,hg⟩ := h.exists_frame
  exact (hg.of_tr he).absIrr

lemma AbsIrr.twist {ρ : GR G A} (h : ρ.AbsIrr) (χ : G →* Aˣ) :
    (ρ.twist χ).AbsIrr := by
  refine top_unique (h.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,rfl⟩
  have : (ρ g).val = ((χ g)⁻¹).val • (ρ.twist χ g).val := by
    rw [twist_apply_val, smul_smul, Units.inv_mul, one_smul]
  change (ρ g).val ∈ Submodule.span A _
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

lemma AbsIrr.change {ρ : GR G A} (h : ρ.AbsIrr) (s : GL (Fin 2) A) :
    (ρ.change s).AbsIrr := by
  let w := Submodule.span A (Set.range fun g ↦ (ρ.change s g).val)
  have hw (x : Mat A) : s.val * x * s⁻¹.val ∈ w := by
    induction x using h.induction with
    | rep g => exact Submodule.subset_span ⟨g,rfl⟩
    | zero => rw [mul_zero, zero_mul]; exact w.zero_mem
    | add x y hx hy => rw [mul_add, add_mul]; exact w.add_mem hx hy
    | smul a x hx => rw [mul_smul_comm, smul_mul_assoc]; exact w.smul_mem _ hx
  refine top_unique fun x _ ↦ ?_
  simpa only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    using hw (s⁻¹.val * x * s.val)

lemma AbsIrr.of_comp {H : Type*} [Monoid H] {ρ : GR G A} {f : H →* G}
    (h : GR.AbsIrr (ρ.comp f)) : ρ.AbsIrr :=
  top_unique (h.ge.trans (Submodule.span_mono (by rintro _ ⟨x,rfl⟩; exact ⟨f x,rfl⟩)))

lemma AbsIrr.schur {ρ : GR G A} (h : ρ.AbsIrr) (m : Mat A)
    (hm : ∀ g, m * (ρ g).val = (ρ g).val * m) :
    ∃ a, scalar _ a = m := by
  change m ∈ Set.range (scalar _)
  rw [← center_eq_range, Semigroup.mem_center_iff]
  intro x
  induction x using h.induction with
  | rep g => exact (hm _).symm
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul a x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

lemma AbsIrr.continuous_of_tr {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [TopologicalSpace A] [IsTopologicalRing A]
    {ρ : GR H A} (h : ρ.AbsIrr) (ht : Continuous ρ.tr) : Continuous ρ := by
  have hc (m : Mat A) : Continuous (fun x ↦ trace (m * (ρ x).val)) := by
    induction m using h.induction with
    | rep g =>
      simp_rw [← Units.val_mul, ← map_mul]
      exact ht.comp (continuous_const.mul continuous_id)
    | zero => simp [continuous_const]
    | add x y hx hy => simp_rw [add_mul, trace_add]; exact hx.add hy
    | smul a x hx => simp_rw [smul_mul_assoc, trace_smul]; exact (continuous_const (y := a)).smul hx
  rw [continuous_iff]
  intro i j
  simpa only [trace_single_mul, one_smul] using hc (single j i 1)

/-! ### Conjugacy via intertwiners -/

def Intertwines (ρ σ : GR G A) (s : Mat A) : Prop :=
  ∀ g, s * (ρ g).val = (σ g).val * s

lemma intertwines_iff (ρ σ : GR G A) (s : GL (Fin 2) A) :
    ρ.Intertwines σ s.val ↔ ρ.change s = σ := by
  simp only [Intertwines, ← Units.val_mul, Units.val_inj, MonoidHom.ext_iff, change_apply,
    mul_inv_eq_iff_eq_mul]

lemma Intertwines.isUnit {ρ σ : GR G A} {s : Mat A} (h : ρ.Intertwines σ s) (hi : σ.AbsIrr)
    {i j : Fin 2} (hu : IsUnit (s i j)) : IsUnit s := by
  have hspan (x : Mat A) : ∃ y, s * y = x * s := by
    induction x using hi.induction with
    | rep g => exact ⟨_, h g⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v, by rw [mul_add, add_mul, hu, hv]⟩
    | smul a _ hx =>
      obtain ⟨u,hu⟩ := hx
      exact ⟨a • u, by rw [mul_smul_comm, smul_mul_assoc, hu]⟩
  rw [← mulVec_surjective_iff_isUnit]
  intro v
  let x := Matrix.of fun k l => if l=i then v k * hu.unit⁻¹.val else 0
  obtain ⟨y,hy⟩ := hspan x
  refine ⟨(fun k ↦ y k j), funext fun k ↦ ?_⟩
  change (s*y) k j = _
  rw [hy, mul_apply]
  have : hu.unit⁻¹.val * s i j = 1 := hu.unit.inv_mul
  simp [x, ite_mul, mul_assoc, this]

section
variable {ρ σ : GR G A}

private lemma AbsIrr.exists_coeff (hr : ρ.AbsIrr) (he : ρ.tr = σ.tr)
    (i : Fin 2) :
    ∃ a : Mat A, ∀ g, trace ((σ g).val * a) = ρ g 0 i := by
  have h (x : Mat A) :
      ∃ y : Mat A, ∀ g, trace ((σ g).val * y) = trace ((ρ g).val * x) := by
    induction x using hr.induction with
    | rep t =>
      refine ⟨(σ t).val, fun g ↦ ?_⟩
      simpa only [tr, map_mul, Units.val_mul] using congrFun he.symm (g*t)
    | zero => exact ⟨0, by simp⟩
    | add _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v, fun _ ↦ by simp only [mul_add, trace_add, hu, hv]⟩
    | smul c _ hx =>
      obtain ⟨u,hu⟩ := hx
      exact ⟨c • u, fun _ ↦ by simp only [mul_smul_comm, trace_smul, hu]⟩
  obtain ⟨y,hy⟩ := h (single i 0 1)
  exact ⟨y, fun g ↦ by rw [hy, trace_mul_comm, trace_single_mul, one_smul]⟩

variable [IsLocalRing A]

lemma AbsIrr.exists_change (hr : ρ.AbsIrr) (he : ρ.tr = σ.tr) :
    ∃ s, ρ.change s = σ := by
  have hs := hr.of_tr he
  choose a ha using hr.exists_coeff he
  have han (i : Fin 2) (g : G) :
      (σ g).val * a i = ∑ j, ρ g j i • a j := by
    refine hs.trace_ext fun t ↦ ?_
    rw [← mul_assoc, ← Units.val_mul, ← map_mul, ha, map_mul]
    simp_rw [Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, ha]
    rw [Units.val_mul, mul_apply]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have ht : trace (a 0) = 1 := by simpa using ha 0 1
  have : ∃ j, IsUnit (a 0 j j) := by
    by_contra! h
    have hmem (j) : a 0 j j ∈ IsLocalRing.maximalIdeal A := h j
    have : trace (a 0) ∈ IsLocalRing.maximalIdeal A := Ideal.sum_mem _ (fun j _ => hmem j)
    rw [ht] at this
    exact this isUnit_one
  obtain ⟨j,hj⟩ := this
  let m := Matrix.of fun k i ↦ a i k j
  have hm : ρ.Intertwines σ m := by
    intro g
    refine Matrix.ext fun k i ↦ ?_
    change _ = ((σ g).val * a i) k j
    rw [han, Matrix.sum_apply]
    rw [mul_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hu := hm.isUnit hs (i := j) (j := 0) hj
  exact ⟨hu.unit, (intertwines_iff ..).mp hm⟩

lemma AbsIrr.exists_strict (hr : ρ.AbsIrr) (he : ρ.tr = σ.tr)
    (f : A →+* B) [IsLocalHom f] (hf : ρ.map f = σ.map f) :
    ∃ s, ρ.change s = σ ∧ GeneralLinearGroup.map f s = 1 := by
  obtain ⟨s,hs⟩ := hr.exists_change he
  let t := GeneralLinearGroup.map f s
  have he' : (ρ.map f).change t = ρ.map f := by
    rw [← map_change, hs, hf]
  obtain ⟨a,ha⟩ := (hr.map f).schur t.val ((intertwines_iff ..).mpr he')
  have hz : f (s 0 0) = a := by
    change t.val 0 0 = a
    rw [← ha]; simp
  have hu : IsUnit (s 0 0) := by
    rw [← isUnit_map_iff f, hz]
    have hd := (isUnit_iff_isUnit_det _).mp t.isUnit
    rw [← ha, scalar_apply, det_diagonal, Fin.prod_univ_two] at hd
    exact isUnit_of_mul_isUnit_left hd
  let m := hu.unit⁻¹.val • s.val
  have hm : ρ.Intertwines σ m := by
    intro g
    rw [mul_smul_comm, smul_mul_assoc, (intertwines_iff ..).mpr hs g]
  have hm0 : m 0 0 = 1 := hu.unit.inv_mul
  have hm' : IsUnit m := hm.isUnit (hr.of_tr he) (by rw [hm0]; exact isUnit_one)
  refine ⟨hm'.unit, (intertwines_iff ..).mp hm, Units.ext ?_⟩
  have hmmap : f.mapMatrix m = f hu.unit⁻¹.val • t.val :=
    Matrix.ext fun i j => map_mul f _ _
  change f.mapMatrix m = 1
  rw [hmmap, ← ha, ← hz, Algebra.smul_def]
  change scalar _ _ * scalar _ _ = 1
  rw [← map_mul, ← map_mul]
  have : hu.unit⁻¹.val * s 0 0 = 1 := hu.unit.inv_mul
  rw [this, map_one, map_one]

end
end GR
end OAI.NumberTheory.Transcendence.Modularity
