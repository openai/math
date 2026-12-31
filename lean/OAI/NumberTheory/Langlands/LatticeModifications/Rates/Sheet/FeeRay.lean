module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.FeePacket
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze.PacketRay
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry

/-!
# The digit-only bill formula

Formula against a packet temperature at duration D. We keep even the
probe-size error explicit, so we do not need an a priori bound on digit
cardinalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet

open Matrix Digit Period Real
open MeasureTheory

variable {ρ : Type} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


private lemma ray_price {A : Type} [Lattice A] {g : Geometry A} [g.Laws]
    {D T r : ℝ} {x : ℝ → A} {y : A}
    (hx : g.Ray D r x) (hy : g.Window 0 T y) (hD : 0 ≤ D) :
    |(g.dSq g.std (x D) + g.dSq g.std y - g.dSq (x D) y)/2 -
      D * g.cost (x D ⊔ y)| ≤ g.dSq g.std y := by
  have h : D ∈ Set.Icc 0 D := ⟨hD,le_rfl⟩
  have nn := g.dSq_nonneg g.valid_std (g.window_join (hx.window h) hy).valid
  obtain ⟨lo,hi⟩ := hx.response h hy
  rw [hx.dSq_std h]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Fintype ρ] [DecidableEq ρ] [Digit.ShellAPI]
  (v : ρ → Sheet p ι)
  {z : ρ → ℝ} {s T D : ℝ}

lemma probe_window (hz : ∀ i, z i ∈ Set.Icc 0 T) :
    (bundleG v).Window 0 T (probeHeat v z) :=
  (Glaze.combine p (fun i => (v i).Rel)).window fun i =>
    ((physical p _).window_delta_std (z i)).mono (hz i).1 (hz i).2

variable {v} [Fr.API p] {B : Matrix ρ ρ ℚ} {f : bundleRel v ≃+ bundleRel v}
  (hv : ∀ i, ∃ T₀, (v i).Valid s D T₀)

include hv

lemma pack_ray : (bundleG v).Ray D (∑ i, (v i).digitRate) (packPath v) := by
  refine (Glaze.combine p (fun i => (v i).Rel)).ray (x := fun i => (v i).digitPath) ?_
  intro i
  obtain ⟨_,hi⟩ := hv i
  exact Fr.path_ray hi.bounds

lemma tinted_ray (f : bundleRel v ≃+ bundleRel v) :
    (bundleG v).Ray D (∑ i, (v i).digitRate) (tinted v f) := by
  have hr i : (physical p (v i).Rel).Ray D (v i).digitRate (v i).digitPath := by
    obtain ⟨_,hi⟩ := hv i
    exact Fr.path_ray hi.bounds
  have hr' := (Glaze.mix p (fun i => (v i).Rel) f).ray hr
  exact hr'

lemma Glazed.bill_eq (h : Glazed v B f)
    (hz : ∀ i, z i ∈ Set.Icc 0 T) (hpos : 0 ≤ D) (hD : T < D) :
    bill v B z =
      (bundleG v).cost (tinted v f D ⊔ probeHeat v z) - ∑ i, z i * (v i).digitRate := by
  have hsup := (bundleG v).window_join ((tinted_ray hv f).window ⟨hpos,le_rfl⟩)
    (probe_window v hz)
  unfold bill
  refine (setIntegral_congr_fun measurableSet_Ioc (fun u hu => h.sector hv hz hD hu)).trans ?_
  choose T₀ hv' using hv
  have idx (i) := (hv' i).integrable_index.const_mul (z i)
  rw [Geometry.cost, hsup.lo_std, sub_zero]
  rw [integral_sub (ShellFacts.integrable_gap (bundleG v).valid_std hsup.valid)
    (integrable_finsetSum _ (fun i _ => idx i))]
  refine congrArg (_ - ·) ?_
  refine (integral_finsetSum _ (fun i _ => idx i)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, (hv' i).integral_index]

lemma Glazed.price (h : Glazed v B f)
    (hz : ∀ i, z i ∈ Set.Icc 0 T) (hpos : 0 ≤ D) (hD : T < D) :
    let g := bundleG v
    let x := tinted v f D
    let y := probeHeat v z
    |(g.dSq g.std x + g.dSq g.std y - g.dSq x y)/2 -
      D * (bill v B z + ∑ i, z i * (v i).digitRate)| ≤ g.dSq g.std y := by
  rw [h.bill_eq hv hz hpos hD, sub_add_cancel]
  exact ray_price (tinted_ray hv f) (probe_window v hz) hpos

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet
