module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Basic
public import OAI.Analysis.Nonarchimedean.ContractiveHom.Metric
public import OAI.RingTheory.Frobenius.MonomialBound
import OAI.RingTheory.Frobenius.PowerSeries
import OAI.RingTheory.Frobenius.Perturbation

/-!
# Contractive lifts of p-basis images

For a finite p-basis with distortion bound `a`, moving each image by a relative error
of at most `r` changes a contractive homomorphism by at most `a * r`, provided
`a ^ 2 * r < 1` and the target is complete. The perturbed map is unique in a
neighborhood of the original one. It preserves any contractive specialization
preserved on the basis.

For an orthogonal p-basis, the formal lift into a power series ring is contractive
into the bounded series ring whenever the prescribed basis images satisfy the
corresponding norm and constant coefficient bounds.
-/

public section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

variable {p : ℕ} [Fact p.Prime]
variable {ι E A : Type*} [Finite ι] [NormedField E] [CharP E p] {x : ι → E}
variable [NormedCommRing A] [IsUltrametricDist A]

section Distortion
variable {a r : ℝ}

/-- Local metric bound from control on p-basis images. -/
theorem IsPBasis.dist_le_of_near
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) {f g : E →+*₁ A}
    (hnear : a * dist g f < 1) (hr : 0 ≤ r)
    (he : ∀ i, ‖g (x i) - f (x i)‖ ≤ r * ‖x i‖) :
    dist g f ≤ a * r := by
  rw [ContractiveHom.dist_le_iff (mul_nonneg (zero_le_one.trans ha.one_le) hr)]
  exact hx.perturb_lipschitz ha hnear hr (f := f.toRingHom) (g := g.toRingHom)
    f.norm_le (g.norm_sub_le f) he

/-- Uniqueness of near maps agreeing on a p-basis. -/
theorem IsPBasis.ext_of_near
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) {f g : E →+*₁ A}
    (hnear : a * dist g f < 1) (he : ∀ i, g (x i) = f (x i)) :
    g = f := by
  simpa using hx.dist_le_of_near ha hnear (le_refl 0) (by simp [he])

variable [CompleteSpace A]

/-- Obtain an actual contractive map for a small change to p-basis images,
with metric bounds expressed in terms of the distortion. -/
theorem IsPBasis.exists_contractive_perturbation
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (f : E →+*₁ A) (Y : ι → A)
    {r : ℝ} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ r * ‖x i‖)
    (hr₀ : 0 ≤ r) (hr : a ^ 2 * r < 1) :
    ∃ g : E →+*₁ A, (∀ i, g (x i) = Y i) ∧ dist g f ≤ a * r ∧
      a * dist g f < 1 ∧ dist g f < 1 := by
  obtain ⟨g, hg, he⟩ := hx.exists_perturbation ha hr₀ hr (f := f.toRingHom) f.norm_le hY
  have ha₀ := zero_le_one.trans ha.one_le
  have har₀ := mul_nonneg ha₀ hr₀
  rw [sq, mul_assoc] at hr
  have har := (le_mul_of_one_le_left har₀ ha.one_le).trans_lt hr
  have hgc (z) : ‖g z‖ ≤ ‖z‖ := by
    rw [← sub_add_cancel (g z) (f z)]
    exact Ultrametric.add ((hg z).trans (mul_le_of_le_one_left (norm_nonneg _) har.le))
      (f.norm_le z)
  let g' : E →+*₁ A := ⟨g, hgc⟩
  have hd : dist g' f ≤ a * r := (ContractiveHom.dist_le_iff har₀).mpr hg
  exact ⟨g', he, hd, (mul_le_mul_of_nonneg_left hd ha₀).trans_lt hr, hd.trans_lt har⟩

/-- Existence preserving a specialization such as the constant-coefficient map. -/
theorem IsPBasis.exists_contractive_perturbation_over
    {A' : Type*} [NormedCommRing A'] [IsUltrametricDist A']
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (f : E →+*₁ A) (Y : ι → A)
    {r : ℝ} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ r * ‖x i‖)
    (hr₀ : 0 ≤ r) (hr : a ^ 2 * r < 1)
    (e : A →+*₁ A') (he : ∀ i, e (Y i) = e (f (x i))) :
    ∃ g : E →+*₁ A, (∀ z, e (g z) = e (f z)) ∧ (∀ i, g (x i) = Y i) ∧
      dist g f ≤ a * r ∧ a * dist g f < 1 ∧ dist g f < 1 := by
  obtain ⟨g, hg, hd, hd', hd''⟩ := hx.exists_contractive_perturbation ha f Y hY hr₀ hr
  have hne := mul_le_mul_of_nonneg_left (e.dist_postcomp_le g f) (zero_le_one.trans ha.one_le)
  have h := hx.ext_of_near ha (hne.trans_lt hd') (fun i => by simp [hg, he])
  exact ⟨g, fun z => DFunLike.congr_fun h z, hg, hd, hd', hd''⟩

end Distortion

/-- With orthogonal p-basis, arbitrary prescribed displacements strictly smaller
than the norms give a near map. -/
theorem IsPBasis.exists_contractive_perturbation_of_orthogonal [CompleteSpace A]
    (hx : IsPBasis p x) (ha : PMonomialBound p x 1)
    (f : E →+*₁ A) (Y : ι → A) (hY : ∀ i, ‖Y i - f (x i)‖ < ‖x i‖) :
    ∃ g : E →+*₁ A, (∀ i, g (x i) = Y i) ∧ dist g f < 1 := by
  open Filter Topology in
  have : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r ∧ ∀ i, ‖Y i - f (x i)‖ < r * ‖x i‖ :=
    (lt_mem_nhds zero_lt_one).and (eventually_all.mpr fun i =>
      (continuous_id'.mul continuous_const).continuousAt.eventually_const_lt
        (by simpa using hY i))
  obtain ⟨r, hr, hr₀, he⟩ := this.exists_lt
  obtain ⟨g, hg, -, -, hd⟩ :=
    hx.exists_contractive_perturbation ha f Y (fun i => (he i).le) hr₀.le (by simpa using hr)
  exact ⟨g, hg, hd⟩

open BoundedSeries

theorem IsPSpanning.boundedSeries_ext' {R : Type*} [CommRing R] [CharP R p] {x : ι → R}
    (hx : IsPSpanning p x) {f g : R →+* BoundedSeries A}
    (hc : ∀ z, constantCoeff (f z) = constantCoeff (g z))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have h : toPowerSeries.comp f = toPowerSeries.comp g :=
    hx.powerSeries_ext hc (fun i => congrArg toPowerSeries (he i))
  exact RingHom.ext fun z => toPowerSeries_injective (DFunLike.congr_fun h z)

theorem IsPSpanning.boundedSeries_ext {R : Type*} [SeminormedCommRing R] [CharP R p] {x : ι → R}
    (hx : IsPSpanning p x) {f g : R →+*₁ BoundedSeries A}
    (hc : ∀ z, constantCoeff (f z) = constantCoeff (g z))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have h : f.toRingHom = g.toRingHom := hx.boundedSeries_ext' hc he
  have ho := DFunLike.congr_fun h
  exact ContractiveHom.ext ho

/-- Arbitrary formal lifts changing p-basis as prescribed exist even contractively,
given orthogonality and bounds on p-basis images. -/
theorem IsPBasis.exists_boundedSeries (hx : IsPBasis p x) (ha : PMonomialBound p x 1)
    (f : E →+*₁ A) (Y : ι → BoundedSeries A)
    (hc : ∀ i, constantCoeff (Y i) = f (x i)) (hY : ∀ i, ‖Y i‖ ≤ ‖x i‖) :
    ∃ g : E →+*₁ BoundedSeries A, (∀ z, constantCoeff (g z) = f z) ∧ ∀ i, g (x i) = Y i := by
  obtain ⟨g, hg, he⟩ :=
    (hx.existsUnique_powerSeriesLift f.toRingHom (fun i => toPowerSeries (Y i)) hc).exists
  have hc' (z) : ‖PowerSeries.constantCoeff (g z)‖ ≤ ‖z‖ := by
    rw [hg]
    exact f.norm_le z
  have hb (z) (n) : ‖PowerSeries.coeff n (g z)‖ ≤ ‖z‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hc' z
    simpa using hx.norm_coeff_le ha zero_le_one zero_le_one (by simp) hc' (by
      intro i m _
      rw [he, coeff_toPowerSeries, one_pow, mul_one, one_mul]
      exact (BoundedSeries.norm_coeff_le (Y i) m).trans (hY i)) z n hn
  exact ⟨mkHom g hb, hg, fun i => toPowerSeries_injective (he i)⟩

end OAI.RingTheory.Frobenius
