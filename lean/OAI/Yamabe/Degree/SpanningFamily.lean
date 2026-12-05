module

public import OAI.Yamabe.Degree.CokernelSpanning
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Degree.EquivariantBumps
import OAI.Yamabe.Degree.SardSmale
import OAI.Yamabe.Degree.Linearization

namespace OAI

/-!
# Equivariant equation deformations

We construct perturbations even independently of an auxiliary parameter.
The equations need not vanish on the given compact set: it is enough to
have free points upstairs and good pairs.

Consider *all* finite-dimensional perturbations. This family is directed
by joining perturbations. At a single point of interest they can yield any
target-space vector by the bump lemma. The cokernel to be covered is finite
dimensional since the derivative is a row block of a Fredholm operator.
Thus a single finite-dimensional perturbation spans there, hence also near
that point by openness of surjectivity. Finally use compactness and transfer
across gauge orbits.
-/

set_option autoImplicit false

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

namespace Transversality

/-- Bundle a finite-dimensional equivariant perturbation. -/
private structure Frame (a : AffineAction G X) (b : SmoothRepresentation G Y) where
  n : ℕ
  perturbation : X → (Fin n → ℝ) →L[ℝ] Y
  isPerturbation : Perturbation a b perturbation

private def space (i : Frame a b) (x : X) : Submodule ℝ Y := (i.perturbation x).range

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
private theorem expand {ν : X → P →L[ℝ] Y} (h : Perturbation a b ν) :
    ∃ i : Frame a b, ∀ x p, ν x p ∈ space i x := by
  let e := (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv
  refine ⟨⟨_, fun x => (ν x).comp e.symm.toContinuousLinearMap, h.sm.clm_comp contDiff_const,
    fun p => h.equiv (e.symm p), fun p => h.compact (e.symm p)⟩, fun x p => ?_⟩
  exact ⟨e p, show ν x (e.symm (e p)) = _ by rw [e.symm_apply_apply]⟩

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
private theorem both {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ν : X → P →L[ℝ] Y} {μ : X → Q →L[ℝ] Y} (h : Perturbation a b ν) (k : Perturbation a b μ) :
    Perturbation a b (fun x => (ν x).coprod (μ x)) := by
  constructor
  · exact (h.sm.clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ P Q))).add
      (k.sm.clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ P Q)))
  · intro v g x
    simp only [ContinuousLinearMap.coprod_apply, map_add]
    exact congrArg₂ _ (h.equiv v.1 g x) (k.equiv v.2 g x)
  · intro v x
    simp only [ContinuousLinearMap.coprod_apply]
    have dh : DifferentiableAt ℝ (fun z => ν z v.1) x :=
      (h.sm.clm_apply contDiff_const).differentiable (by simp) x
    have dk : DifferentiableAt ℝ (fun z => μ z v.2) x :=
      (k.sm.clm_apply contDiff_const).differentiable (by simp) x
    rw [fderiv_fun_add dh dk]
    exact (h.compact v.1 x).add (k.compact v.2 x)

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
private theorem together : Directed (· ≤ ·) (space (a := a) (b := b)) := by
  intro i j
  obtain ⟨k, hk⟩ := expand (both i.isPerturbation j.isPerturbation)
  refine ⟨k, ?_, ?_⟩
  · rintro x _ ⟨p, rfl⟩
    simpa using hk x (p, 0)
  · rintro x _ ⟨p, rfl⟩
    simpa using hk x (0, p)

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
private theorem empty_frame : Nonempty (Frame a b) := by
  refine ⟨0, fun _ => 0, contDiff_const, fun _ _ _ => (map_zero _).symm, ?_⟩
  intro p x
  simp
  exact isCompactOperator_zero

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem covers (ha : a.Regular) (hb : b.CompactDerivative) {x : X} (hx : a.Free x)
    (y : Y) : ∃ i : Frame a b, y ∈ space i x := by
  obtain ⟨ψ, sm, equiv, value, comp⟩ := exists_column ha b hx y
  let L := ContinuousLinearMap.smulRightL ℝ ℝ Y (ContinuousLinearMap.id ℝ ℝ)
  have good : Perturbation a b (fun x => L (ψ x)) := by
    constructor
    · exact L.contDiff.comp sm
    · intro p g z
      change p • ψ _ = b.lin g (p • ψ _)
      rw [map_smul, equiv]
    · intro p z
      change IsCompactOperator (fderiv ℝ (p • ψ) z)
      rw [((sm.differentiable (by simp) z).hasFDerivAt.const_smul p).fderiv]
      exact (comp hb z).smul p
  obtain ⟨i, hi⟩ := expand good
  use i
  simpa [L, value] using hi x 1

/-- A directed family of supplemental columns covering the range space
must span the finite-dimensional deficiency at finite stage. -/
private theorem supplement {W Y : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y]
    (S : Submodule ℝ W) (p : W →ₗ[ℝ] Y)
    (fd : FiniteDimensional ℝ (W ⧸ S))
    {ι : Type*} [Nonempty ι] (U : ι → Submodule ℝ Y)
    (dir : Directed (· ≤ ·) U)
    (cover : ∀ y, ∃ i, y ∈ U i) :
    ∃ i, ∀ y : W, ∃ z, p z ∈ U i ∧ y - z ∈ S := by
  let D i := ((U i).comap p).map S.mkQ
  have hd : Directed (· ≤ ·) D := by
    intro i j
    obtain ⟨k, hi, hj⟩ := dir i j
    exact ⟨k, Submodule.map_mono (Submodule.comap_mono hi),
      Submodule.map_mono (Submodule.comap_mono hj)⟩
  have hu : ⊤ ≤ ⨆ i, D i := by
    rintro y -
    obtain ⟨w, rfl⟩ := S.mkQ_surjective y
    obtain ⟨i, hi⟩ := cover (p w)
    exact Submodule.mem_iSup_of_mem i ⟨w, hi, rfl⟩
  have hc : IsCompactElement (⊤ : Submodule ℝ (W ⧸ S)) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc (range D) _ (range_nonempty D)
    hd.directedOn_range (isLUB_sSup _) hu
  use i
  intro y
  obtain ⟨z, hz, he⟩ := hi (show S.mkQ y ∈ (⊤ : Submodule ℝ (W ⧸ S)) from trivial)
  exact ⟨z, hz, (Submodule.Quotient.eq S).mp he.symm⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem reaches (ha : a.Regular) (hb : b.CompactDerivative)
    {x : X} (hx : a.Free x) {f : X → Y} (fred : (linearization a f x).IsFredholm) :
    ∃ i : Frame a b, Spans f i.perturbation x := by
  obtain ⟨B, -, hB⟩ := fred.exists_fredholm_augmentation
  have dir : Directed (· ≤ ·) (fun i : Frame a b => space i x) := by
    intro i j
    obtain ⟨k, hi, hj⟩ := together i j
    exact ⟨k, hi x, hj x⟩
  have : Nonempty (Frame a b) := empty_frame
  obtain ⟨i, hi⟩ := supplement _ (.fst ℝ Y (Lie G)) hB.cok_finiteDimensional _ dir (covers ha hb hx)
  use i
  intro y
  obtain ⟨z, ⟨p, hp⟩, v, hv⟩ := hi (y, 0)
  use (p, v)
  change i.perturbation x p = z.1 at hp
  rw [ContinuousLinearMap.coprod_apply, hp,
    show fderiv ℝ f x v = y - z.1 from congrArg Prod.fst hv]
  exact add_sub_cancel _ _

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
private theorem enlarge {i j : Frame a b} (h : space i ≤ space j)
    {f : X → Y} {x : X} (s : Spans f i.perturbation x) : Spans f j.perturbation x := by
  intro y
  obtain ⟨⟨p, v⟩, rfl⟩ := s y
  obtain ⟨q, hq⟩ := h x (show i.perturbation x p ∈ space i x from ⟨p, rfl⟩)
  exact ⟨(q, v), congrArg (· + fderiv ℝ f x v) hq⟩

omit [CompleteSpace Y] [CompleteSpace X] in
private theorem act {i : Frame a b} {f : X → Y} {x : X}
    (e : Equivariant a b f) (s : Spans f i.perturbation x) (g : G) :
    Spans f i.perturbation (a.act g x) := by
  intro y
  obtain ⟨y, rfl⟩ := (b.lin g).surjective y
  obtain ⟨⟨p, v⟩, rfl⟩ := s y
  use (p, a.lin g v)
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply, map_add]
  exact congrArg₂ _ (i.isPerturbation.equiv p g x) ((e.iso g x).eqn v)

public theorem exists_spanning_family {T : Type*} [TopologicalSpace T]
    (ha : a.Regular) (hb : b.CompactDerivative)
    {f : T → X → Y} {K : Set (T × X)}
    (compact : IsCompact ((Prod.map id a.orbitProjection) '' K))
    (free : ∀ z ∈ K, a.Free z.2)
    (sm : ∀ z ∈ K, SmoothFamilyAt f z.1 z.2)
    (equiv : ∀ z ∈ K, Equivariant a b (f z.1))
    (fred : ∀ z ∈ K, (linearization a (f z.1) z.2).IsFredholm) :
    ∃ (n : ℕ) (ν : X → (Fin n → ℝ) →L[ℝ] Y), Perturbation a b ν ∧
      ∀ z ∈ K, Spans (f z.1) ν z.2 := by
  have : Nonempty (Frame a b) := empty_frame
  let A (i : Frame a b) : Set (T × X) := {z | Spans (f z.1) i.perturbation z.2}
  let q := Prod.map (@id T) a.orbitProjection
  let U i := q '' interior (A i)
  have op i : IsOpen (U i) :=
    (IsOpenMap.id.prodMap a.isOpenMap_q) _ isOpen_interior
  have cover : q '' K ⊆ ⋃ i, U i := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := reaches ha hb (free z hz) (fred z hz)
    refine mem_iUnion.mpr ⟨i, z, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    let P := Fin i.n → ℝ
    have c : ContinuousAt (fun w : T × X => (i.perturbation w.2).coprod (fderiv ℝ (f w.1) w.2)) z :=
      ((i.isPerturbation.sm.continuous.comp continuous_snd).continuousAt.clm_comp
        (continuousAt_const (y := ContinuousLinearMap.fst ℝ P X))).add
      ((sm z hz).2.2.clm_comp
        (continuousAt_const (y := ContinuousLinearMap.snd ℝ P X)))
    exact c (isOpen_surjective.mem_nhds hi)
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨k, hi, hj⟩ := together i j
    exact ⟨k, image_mono (interior_mono (fun _ => enlarge hi)),
      image_mono (interior_mono (fun _ => enlarge hj))⟩
  obtain ⟨i, hi⟩ := compact.elim_directed_cover U op cover dir
  refine ⟨i.n, i.perturbation, i.isPerturbation, ?_⟩
  rintro ⟨t, x⟩ hz
  obtain ⟨⟨t', x'⟩, hs, eq⟩ := hi ⟨_, hz, rfl⟩
  obtain ⟨rfl, he⟩ : t' = t ∧ a.orbitProjection x' = a.orbitProjection x := Prod.mk.inj eq
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp he
  exact act (equiv _ hz) (interior_subset hs) g

public theorem exists_spanning (ha : a.Regular) (hb : b.CompactDerivative)
    {f : X → Y} {K : Set X}
    (compact : IsCompact (a.orbitProjection '' K)) (free : ∀ x ∈ K, a.Free x)
    (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (equiv : Equivariant a b f)
    (fred : ∀ x ∈ K, (linearization a f x).IsFredholm) :
    ∃ (n : ℕ) (ν : X → (Fin n → ℝ) →L[ℝ] Y), Perturbation a b ν ∧
      ∀ x ∈ K, Spans f ν x := by
  let L := (fun x => ((), x)) '' K
  have comp : IsCompact (Prod.map id a.orbitProjection '' L) := by
    simpa [L, ← image_comp] using compact.image (continuous_const (y := ()) |>.prodMk continuous_id)
  have proj : ∀ z ∈ L, z.2 ∈ K := by rintro _ ⟨x, hx, rfl⟩; exact hx
  have smooth : ∀ z ∈ L, SmoothFamilyAt (fun _ => f) z.1 z.2 := by
    intro z hz
    have h := sm z.2 (proj _ hz)
    exact ⟨h, h.continuousAt.comp continuousAt_snd,
      (h.fderiv_right (m := ∞) (by simp)).continuousAt.comp continuousAt_snd⟩
  obtain ⟨n, ν, hν, s⟩ := exists_spanning_family ha hb comp
    (fun _ hz => free _ (proj _ hz)) smooth (fun _ _ => equiv)
    (fun _ hz => fred _ (proj _ hz))
  exact ⟨n, ν, hν, fun x hx => s ((), x) ⟨x, hx, rfl⟩⟩

omit [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ P] in
public theorem Spans.surjective {f : X → Y} {ν : X → P →L[ℝ] Y} {x : X}
    (h : Spans f ν x) (hf : ContDiffAt ℝ ∞ f x) (hν : ContDiff ℝ ∞ ν) :
    Surjective (fderiv ℝ (uncurry (fun p x => f x + ν x p)) (0, x)) := by
  let z : P × X := (0, x)
  have h₁ := (hf.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hg := (hν.differentiable (by simp) x).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ))
  have h₂ := hg.clm_apply (hasFDerivAt_fst (𝕜 := ℝ))
  have d := (h₁.add h₂).fderiv
  change fderiv ℝ (uncurry (fun p x => f x + ν x p)) (0, x) = _ at d
  rw [d]
  intro y
  obtain ⟨⟨p, v⟩, rfl⟩ := h y
  exact ⟨(p, v), by simp [z, add_comm]⟩

end Transversality

variable {f : X → Y} {K : Set X} {o : OrientationField a f}

public theorem OrientedEquation.exists_spanning (h : OrientedEquation a b f K o) :
    ∃ (n : ℕ) (ν : X → (Fin n → ℝ) →L[ℝ] Y), Transversality.Perturbation a b ν ∧
      ∀ x ∈ K, Transversality.Spans f ν x := by
  exact Transversality.exists_spanning h.aGood h.bGood h.compact h.free
    (fun _ hx => (h.soundAt hx).sm) h.equiv (fun _ hx => (h.soundAt hx).fredholm)

public theorem OrientedEquation.exists_joint (h : OrientedEquation a b f K o) :
    ∃ (n : ℕ) (F : (Fin n → ℝ) → X → Y), F 0 = f ∧
      (∀ p, Equivariant a b (F p)) ∧
      (∀ x ∈ K, ∀ᶠ z in 𝓝 (0, x), ContDiffAt ℝ ∞ (uncurry F) z) ∧
      (∀ x ∈ K, Surjective (fderiv ℝ (uncurry F) (0, x))) := by
  obtain ⟨n, ν, hν, s⟩ := h.exists_spanning
  refine ⟨n, fun p x => f x + ν x p, by ext; simp, ?_, ?_, fun x hx =>
    (s x hx).surjective (h.soundAt hx).sm hν.sm⟩
  · intro p g x
    rw [map_add]
    exact congrArg₂ _ (h.equiv g x) (hν.equiv p g x)
  · intro x hx
    filter_upwards [continuousAt_snd.preimage_mem_nhds (h.sound x hx)] with z hz
    exact (hz.sm.comp z contDiffAt_snd).add
      ((hν.sm.comp contDiff_snd).clm_apply contDiff_fst).contDiffAt

end Yamabe.Degree

end

end OAI
