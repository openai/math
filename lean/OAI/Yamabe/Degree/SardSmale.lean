module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import OAI.Analysis.Sard.CriticalValues

namespace OAI

/-!
# Sliced Sard–Smale (local form)

We need upper compactness mod gauge only along the configurations being counted;
no second countability hypothesis on a global space or quotient is wanted.
Here we prove the generic regularity step locally. The gauge layer will combine
it with isolation, compactness of the orbit set, and invariant perturbations
to get transversality for families.
-/

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree.Transversality

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth map with bijective derivative is a diffeomorphism locally. -/
public theorem smooth_inverse_chart [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (d : Bijective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ x ∈ e.source ∧
      (∀ y ∈ e.source, ContDiffAt ℝ ∞ e y) ∧
      (∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr d.1) (LinearMap.range_eq_top.mpr d.2)
  have hx := h.self_of_nhds
  have hx' : HasFDerivAt f L.toContinuousLinearMap x :=
    (hx.differentiableAt (by simp)).hasFDerivAt
  let k := hx.toOpenPartialHomeomorph f hx' (by simp)
  let s := {y | ContDiffAt ℝ ∞ f y ∧ (fderiv ℝ f y).IsInvertible}
  have hs : s ∈ 𝓝 x := h.and
    ((hx.fderiv_right (m := ∞) (by simp)).continuousAt L.nhds)
  let e := k.restr s
  have hs' {y} (hy : y ∈ e.source) : y ∈ s := interior_subset hy.2
  refine ⟨e, rfl, ⟨hx.mem_toOpenPartialHomeomorph_source hx' _, mem_interior_iff_mem_nhds.mpr hs⟩,
    fun _ hy => (hs' hy).1, ?_⟩
  intro y hy
  obtain ⟨h₁, r, hr⟩ := hs' (e.map_target hy)
  exact e.contDiffAt_symm (f₀' := r) hy
    (by rw [hr]; exact (h₁.differentiableAt (by simp)).hasFDerivAt) h₁

/-- Flatten a submersion with finite-dimensional kernel. Use linear functions
for the supplemental coordinates, making this useful also in implicit proofs. -/
public theorem smooth_foliation_chart [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (d : Surjective (fderiv ℝ f x))
    (fin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ f x).toLinearMap)) :
    let K := LinearMap.ker (fderiv ℝ f x).toLinearMap
    ∃ (p : E →L[ℝ] K) (e : OpenPartialHomeomorph E (F × K)),
      ⇑e = (fun y => (f y, p y)) ∧ x ∈ e.source ∧
      (∀ y ∈ e.source, ContDiffAt ℝ ∞ e y) ∧
      (∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) := by
  let L := fderiv ℝ f x
  let K := LinearMap.ker L.toLinearMap
  have : FiniteDimensional ℝ K := fin
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  use p
  apply smooth_inverse_chart
  · exact h.mono fun y hy => hy.prodMk p.contDiff.contDiffAt
  rw [((h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk p.hasFDerivAt).fderiv]
  change Bijective (fun y => (L y, p y))
  constructor
  · rintro a b he
    have ⟨he₁, he₂⟩ := Prod.mk.inj he
    let z : K := ⟨a-b, show L (a-b) = 0 by rw [map_sub, he₁, sub_self]⟩
    have hz : z = 0 := by
      rw [←hp z]
      change p (a-b) = 0
      rw [map_sub, he₂, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  · rintro ⟨a, b⟩
    obtain ⟨y, hy : L _ = _⟩ := d a
    let z := b - p y
    use y + z
    change (L (y + z), p (y + z)) = _
    rw [map_add, map_add, hy, hp]
    have hz : L z = 0 := z.prop
    rw [hz, add_zero, add_sub_cancel]

/-- Openness; no finiteness or splitting needed. -/
public theorem isOpen_surjective [CompleteSpace E] [CompleteSpace F] :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  apply isOpen_iff_mem_nhds.mpr
  intro L h
  let inv := L.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.mpr h)
  have pos : 0 < inv.nnnorm := L.nonlinearRightInverseOfSurjective_nnnorm_pos _
  have ev : ∀ᶠ B in 𝓝 L, ‖B - L‖₊ < inv.nnnorm⁻¹ :=
    ((continuous_id.sub continuous_const).nnnorm.tendsto L)
      (gt_mem_nhds (by simpa using pos))
  filter_upwards [ev] with B hb
  have he : ApproximatesLinearOn B L univ ‖B - L‖₊ := by
    intro x _ y _
    rw [← map_sub]
    exact (B - L).le_opNorm _
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_nonempty_interior'
  refine ⟨B 0, mem_interior_iff_mem_nhds.mpr ?_⟩
  change range B ∈ _
  simpa [image_univ] using he.image_mem_nhds inv (x := 0) univ_mem (Or.inr hb)

open MeasureTheory in
/-- Category version of Sard, using Sard and σ-compactness of the critical image. -/
public theorem residual_regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {S : Set E} (op : IsOpen S)
    (h : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in residual F, ∀ x ∈ S, f x = y → Surjective (fderiv ℝ f x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  borelize F
  let μ := (Measure.addHaar : Measure F)
  let C := S ∩ {x | ¬ Surjective (fderiv ℝ f x)}
  have loc : IsLocallyClosed C := by
    let A := S ∩ {x | Surjective (fderiv ℝ f x)}
    have oa : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      refine inter_mem (op.mem_nhds hx.1) ?_
      exact ((h x hx.1).fderiv_right (m := ∞) (by simp)).continuousAt
        (isOpen_surjective.mem_nhds hx.2)
    have eq : C = S ∩ Aᶜ := by ext; simp [C, A]; exact Or.inl
    exact ⟨_, _, op, oa.isClosed_compl, eq⟩
  have := loc.locallyCompactSpace
  have sc : IsSigmaCompact C := isSigmaCompact_iff_sigmaCompactSpace.mpr (by infer_instance)
  have im := sc.image_of_continuousOn (f := f)
    (fun x hx => (h x hx.1).continuousAt.continuousWithinAt)
  have zero : μ (f '' C) = 0 := Analysis.Sard.measure_criticalValues μ f S op h
  filter_upwards [IsMeagre.of_isSigmaCompact_null im zero] with y hy
  intro x hx he
  by_contra hs
  exact hy ⟨x, ⟨hx, hs⟩, he⟩

/-- Generic transversality for finitely-parametrized equations near a joint regular point. -/
public theorem transverse_parameters [CompleteSpace E] [CompleteSpace F]
    [FiniteDimensional ℝ P] {f : P → E → F} {z : P × E}
    (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (uncurry f) y)
    (d : Surjective (fderiv ℝ (uncurry f) z))
    (fin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (uncurry f) z).toLinearMap)) :
    ∃ U ∈ 𝓝 z, ∀ᶠ p in residual P, ∀ x, (p, x) ∈ U → f p x = 0 →
      Surjective (fderiv ℝ (f p) x) := by
  have := FiniteDimensional.complete ℝ P
  obtain ⟨q, e, he, hz, -, sm⟩ := smooth_foliation_chart h d fin
  have sur : ∀ᶠ y in 𝓝 z, Surjective (fderiv ℝ (uncurry f) y) :=
    ((h.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt)
      (isOpen_surjective.mem_nhds d)
  refine ⟨_, inter_mem (e.open_source.mem_nhds hz) (h.and sur), ?_⟩
  let g := fun k => e.symm (0, k)
  have op : IsOpen {k | (0, k) ∈ e.target} :=
    e.open_target.preimage (continuous_const.prodMk continuous_id)
  have smooth_g k (hk : (0, k) ∈ e.target) : ContDiffAt ℝ ∞ g k :=
    (sm _ hk).comp k (contDiffAt_const.prodMk contDiffAt_id)
  -- Apply finite-dimensional Sard to the projection from the universal zero set.
  filter_upwards [residual_regular op (f := fun k => (g k).1)
    (fun k hk => (smooth_g k hk).fst)] with p hp
  rintro x ⟨hx, hsm, ds⟩ zero b
  let k := q (p, x)
  have ek : e (p, x) = (0, k) := by simp [he, k, zero]
  have hk : (0, k) ∈ e.target := ek ▸ e.map_source hx
  have gk : g k = (p, x) := by unfold g; rw [← ek, e.left_inv hx]
  obtain ⟨a, ha⟩ := ds b
  obtain ⟨u, hu⟩ := hp _ hk (congrArg Prod.fst gk) a.1
  -- Thus we can hit any pure parameter, even staying tangent to the zero set.
  let v := fderiv ℝ g k u
  have dg := ((smooth_g k hk).differentiableAt (by simp)).hasFDerivAt
  rw [dg.fst.fderiv] at hu
  change v.1 = a.1 at hu
  have eg : uncurry f ∘ g =ᶠ[𝓝 k] fun _ => 0 := by
    filter_upwards [op.mem_nhds hk] with w hw
    have hw' := e.right_inv hw
    rw [he] at hw'
    exact (Prod.mk.inj hw').1
  let L := fderiv ℝ (uncurry f) (p, x)
  have df : HasFDerivAt (uncurry f) L (p, x) := (hsm.differentiableAt (by simp)).hasFDerivAt
  have df' : HasFDerivAt (uncurry f) L (g k) := by rw [gk]; exact df
  have chain := (df'.comp k dg).fderiv
  rw [eg.fderiv_eq, fderiv_fun_const] at chain
  have hv : L v = 0 := DFunLike.congr_fun chain.symm u
  use a.2 - v.2
  have dx := df.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
  change HasFDerivAt (f p) _ x at dx
  rw [dx.fderiv]
  change L (0, a.2 - v.2) = _
  rw [show ((0 : P), a.2 - v.2) = a-v from Prod.ext (by simp [hu]) rfl, map_sub, hv, sub_zero]
  exact ha

private theorem finite_extend [FiniteDimensional ℝ P]
    (L : P × E →L[ℝ] F) (l : E →L[ℝ] F)
    (h : ∀ x, L (0, x) = l x)
    (fd : FiniteDimensional ℝ (LinearMap.ker l.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
  let K := LinearMap.ker l.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ℝ] K)
  refine FiniteDimensional.of_injective
    ((LinearMap.prodMap (LinearMap.id (R := ℝ) (M := P)) g).comp
      (LinearMap.ker L.toLinearMap).subtype) ?_
  apply injective_iff_map_eq_zero _ |>.mpr
  rintro ⟨⟨p, x⟩, hx⟩ eq
  obtain ⟨rfl, e⟩ : p = 0 ∧ g x = 0 := Prod.mk.inj eq
  have kx : x ∈ K := show l x = 0 from (h x).symm.trans hx
  have t := (DFunLike.congr_fun hg ⟨x, kx⟩).symm.trans e
  exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val t))

variable {S H : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/--
Local sliced variant. `V` is infinitesimal gauge direction at `x`, `B`
a left inverse. Augment vertical derivative with B for Fredholm.
`S` denotes extra unknowns, e.g. time; transversality is in `S × E`.
-/
public theorem sliced
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace H]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ S]
    {f : P → S × E → F} {p₀ : P} {s : S} {x : E}
    (h : ∀ᶠ y in 𝓝 (p₀, s, x), ContDiffAt ℝ ∞ (uncurry f) y)
    (d : Surjective (fderiv ℝ (uncurry f) (p₀, s, x)))
    (V : H → E) (B : E →L[ℝ] H) (left : LeftInverse B V)
    (kill : ∀ u, fderiv ℝ (fun x => f p₀ (s, x)) x (V u) = 0)
    (fin : FiniteDimensional ℝ
      (LinearMap.ker ((fderiv ℝ (fun x => f p₀ (s, x)) x).prod B).toLinearMap)) :
    ∃ U ∈ 𝓝 (p₀, s, x), ∀ᶠ p in residual P, ∀ z : S × E, (p, z) ∈ U →
      f p z = 0 → B (z.2 - x) = 0 →
      DifferentiableAt ℝ (f p) z ∧ Surjective (fderiv ℝ (f p) z) := by
  -- Impose the slicing condition as an additional equation.
  let g := fun p z => (f p z, B z.2 - B x)
  let r := (p₀, s, x)
  let D := fderiv ℝ (uncurry f) r
  let d₀ := fderiv ℝ (fun x => f p₀ (s, x)) x
  have df : HasFDerivAt (uncurry f) D (p₀, s, x) :=
    (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have col (b : E) : D (0, 0, b) = d₀ b := by
    symm
    have he := df.comp x (f := fun y => (p₀, s, y)) ((hasFDerivAt_const p₀ x).prodMk
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)))
    exact DFunLike.congr_fun he.fderiv b
  let Bs := (B.comp (.snd ℝ S E)).comp (.snd ℝ P _)
  have gb : HasFDerivAt (fun y => Bs y - B x) Bs r := Bs.hasFDerivAt.sub_const _
  have dg : fderiv ℝ (uncurry g) r = D.prod Bs := (df.prodMk gb).fderiv
  have onto : Surjective (fderiv ℝ (uncurry g) r) := by
    rw [dg]
    rintro ⟨v, w⟩
    obtain ⟨b, hb⟩ := d v
    -- Gauge corrector realizes the missing gauge row without affecting the other.
    let z := V (w - Bs b)
    use b + (0, 0, z)
    apply Prod.ext
    · change D _ = _
      rw [map_add, col, show d₀ z = 0 from kill _, add_zero]
      exact hb
    · change Bs _ = _
      rw [map_add]
      change Bs b + B (V _) = w
      rw [left, add_sub_cancel]
  have fg : FiniteDimensional ℝ
      (LinearMap.ker (fderiv ℝ (uncurry g) r).toLinearMap) := by
    rw [dg]
    apply finite_extend _
      ((D.prod Bs).comp (.inr ℝ P (S × E))) (fun _ => rfl)
    exact finite_extend _ (d₀.prod B) (fun v => Prod.ext (col v) rfl) fin
  have gs : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ ∞ (uncurry g) y :=
    h.mono fun _ hy => hy.prodMk (Bs.contDiff.contDiffAt.sub contDiffAt_const)
  have := FiniteDimensional.complete ℝ S
  obtain ⟨U, hU, t⟩ := transverse_parameters gs onto fg
  refine ⟨_, inter_mem hU gs, ?_⟩
  filter_upwards [t] with p hp
  rintro z ⟨hz, hsm⟩ eq bz
  change ContDiffAt ℝ ∞ (uncurry g) (p, z) at hsm
  have sm : DifferentiableAt ℝ (g p) z :=
    (hsm.differentiableAt (by simp)).comp z
      ((differentiableAt_const p).prodMk differentiableAt_id)
  refine ⟨sm.fst, ?_⟩
  intro y
  have zero : g p z = 0 := Prod.ext eq (by simpa [g, ← map_sub] using bz)
  obtain ⟨v, hv⟩ := hp z hz zero (y, 0)
  have dv := sm.hasFDerivAt.fst
  change HasFDerivAt (f p) _ z at dv
  exact ⟨v, by rw [dv.fderiv]; exact congrArg Prod.fst hv⟩

end Yamabe.Degree.Transversality

end

end OAI
