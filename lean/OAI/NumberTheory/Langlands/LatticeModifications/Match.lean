module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mer
public import OAI.NumberTheory.Langlands.LatticeModifications.MerPole

/-!
# Integral frames versus meromorphic frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt

section

namespace Gauge

variable {n : ℕ} {E R S : Type} [CommRing R] [NormedCommRing S]

lemma range_iff_pole_zero {f : R →+* S} (inj : Function.Injective f)
    (hf : ∀ x, ‖x‖ ≤ 1 ↔ ∃ y, f y = x) (x : Gauge n E S) :
    (∃ y, map f y = x) ↔ x.Pole 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    constructor
    · intro e i j
      rw [Real.exp_zero]
      exact (hf _).mpr ⟨matrix y e i j,rfl⟩
    · rw [← map_inv]
      intro e i j
      rw [Real.exp_zero]
      exact (hf _).mpr ⟨matrix y⁻¹ e i j,rfl⟩
  · intro h
    have key (u : MatFamily n E S) (hu : u.Pole 0) : ∃ v, MatFamily.map f v = u := by
      choose a ha using fun e i j => (hf _).mp (by simpa using hu e i j : ‖u e i j‖ ≤ 1)
      exact ⟨fun e => Matrix.of (a e), by ext; apply ha⟩
    obtain ⟨u,hu⟩ := key _ h.1
    obtain ⟨v,hv⟩ := key _ h.2

    have huv : u * v = 1 := MatFamily.map_injective inj (by simp [hu,hv])
    have hvu : v * u = 1 := MatFamily.map_injective inj (by simp [hu,hv])
    exact ⟨ofMatrix u v huv hvu, matrix_injective hu⟩

variable {T : Type} [NormedCommRing T]

lemma pole_map_isometry (f : S →+* T) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (x : Gauge n E S) (b : ℝ) :
    Pole (map f x) b ↔ x.Pole b := by
  rw [Pole, Pole, ← map_inv]
  have key (y : Gauge n E S) :
      (matrix (map f y)).Pole b ↔ (matrix y).Pole b := by
    change (∀ e i j, ‖f (matrix y e i j)‖ ≤ Real.exp b) ↔ _
    simp_rw [hf]; rfl
  rw [key,key]

end Gauge
end

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

namespace Gauge

lemma mf_pole_zero_iff (x : Gauge n E M) :
    x.Pole 0 ↔ ∃ y, map MF.of y = x :=
  (range_iff_pole_zero MF.of_injective MF.norm_le_one_iff x).symm

lemma wb_pole_zero_iff (x : Gauge n E B) :
    x.Pole 0 ↔ ∃ y, map WB.of y = x :=
  (range_iff_pole_zero WB.of_injective WB.norm_le_one_iff x).symm

lemma pole_mf_of (x : Gauge n E R) : Pole (map MF.of x) 0 :=
  (mf_pole_zero_iff _).mpr ⟨_,rfl⟩

lemma pole_ofWB (x : Gauge n E B) (b : ℝ) :
    Pole (map MF.ofWB x) b ↔ x.Pole b :=
  pole_map_isometry MF.ofWB MF.norm_ofWB _ _

end Gauge

namespace Coset

abbrev toMer : Coset n E A R → Coset n E B M :=
  map WB.of MF.of MF.of_algebraMap

lemma toMer_mk (x : Gauge n E R) :
    toMer (mk A x) = mk B (Gauge.map MF.of x) := rfl

lemma toMer_injective : Function.Injective (toMer : Coset n E A R → _) := by
  intro v w
  cases v; cases w
  rename_i x y
  rw [toMer_mk, toMer_mk, mk_eq_mk, mk_eq_mk]
  rintro ⟨g,hg⟩
  have hp : g.Pole 0 := by
    rw [← Gauge.pole_ofWB]
    change Gauge.map MF.of x * Gauge.map MF.ofWB g = _ at hg
    rw [← inv_mul_eq_iff_eq_mul.mpr hg.symm, ← map_inv, ← map_mul]
    exact Gauge.pole_mf_of _
  obtain ⟨a,rfl⟩ := (Gauge.wb_pole_zero_iff _).mp hp
  refine ⟨a,Gauge.map_injective MF.of_injective ?_⟩
  rw [map_mul, ← hg]
  congr 1
  ext
  exact MF.of_algebraMap _

/-- The meromorphic lattice can be expressed with an integral basis. -/
def HasMatch (L : Coset n E B M) : Prop := ∃ L', toMer L' = L

lemma hasMatch_of_pole {x : Gauge n E M} (h : x.Pole 0) : HasMatch (mk B x) := by
  obtain ⟨a,rfl⟩ := (Gauge.mf_pole_zero_iff _).mp h
  exact ⟨mk A a,rfl⟩

end Coset

namespace Tags.String

lemma map_toMer_injective (π : E ≃ E) (t : P.Panel → Tag p K) :
    Function.Injective (map (Tags.toMer π t)) := by
  intro x y h
  apply Tags.String.ext
  · funext j
    exact Coset.toMer_injective (congrArg (·.lat j) h)
  · funext i
    exact Coset.toMer_injective (congrArg (·.aux i) h)

end Tags.String
end OAI.NumberTheory.Langlands.LatticeModifications
