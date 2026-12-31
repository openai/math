module

public import OAI.NumberTheory.Langlands.Tensor.Spectral

/-! 
# Ordinary spectrum in multiplicative units

P1 `tensor:geometry` ordinary spectrum statements in
not-logarithmic notation. As elsewhere see
`Restrictions` for the match with
rectangular arrays.
 -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open scoped Classical BigOperators

open scoped NNReal

/-- Ordinary spectrum in multiplicative units. -/
def ordinarySpectrum (X K : Type) [Finite X] [Nonempty X] [Field K] :
    Set (Test X K → ℝ≥0) :=
  {φ | (∃ f : Test X K →+* ℝ≥0, ⇑f = φ) ∧
    ∀ x y, Test.Restricts .trivial x y → φ y ≤ φ x}

namespace SpectralGeometry

variable {X K : Type} [Field K]

/-- The coordinatewise exponential of p/w as nonnegative reals. -/
def exps (w : ℝ) (p : Price X K) (x : Test X K) : ℝ≥0 :=
  ⟨mass w (p x), mass_nonneg ..⟩

/-- Logarithmic units. -/
def logs (w : ℝ) (φ : Test X K → ℝ≥0) : Price X K :=
  fun x => ↑w * wlog (φ x)

variable {w : ℝ}

theorem exps_logs (hw : 0 < w) (φ : Test X K → ℝ≥0) : exps w (logs w φ) = φ :=
  funext (fun x => Subtype.ext (mass_credit hw.ne' (φ x).coe_nonneg))

theorem continuous_exps (hw : 0 < w) : Continuous (exps (X := X) (K := K) w) :=
  continuous_pi fun x => Continuous.subtype_mk
    (continuous_wexp.comp <| (continuous_const_mul_price (inv_pos.mpr hw).le).comp
      (show Continuous (fun p : Price X K => p x) from continuous_apply x)) _

variable [Finite X]

theorem exps_mem_iff [Nonempty X] (h : SpectralGeometry)
    (hw : 0 < w) (p : Price X K) :
    exps w p ∈ ordinarySpectrum X K ↔ p ∈ spectrum X K w := by
  rw [h.spectrum_iff hw]
  have madd (a b : WithBot ℝ) :
      mass w (soft w (fun i : Bool => if i then a else b)) = mass w a + mass w b := by
    simp [mass_soft hw,finsum_eq_sum_of_fintype]
  constructor
  · rintro ⟨⟨f,hf⟩,mono⟩
    have eq (x) : mass w (p x) = f x := congrArg Subtype.val (congrFun hf x).symm
    have inj := (strictMono_mass hw).injective
    exact {
      zero := inj (by simp [eq,mass_bot hw.ne'])
      one := inj (by simp [eq])
      mul := fun _ _ => inj (by simp [mass_add,eq])
      add := fun _ _ => inj (by simp [madd,eq])
      mono := fun _ _ r => (strictMono_mass hw).le_iff_le.mp (mono _ _ r) }
  · intro hp
    refine ⟨⟨{ toFun := exps w p
               map_zero' := ?_
               map_one' := ?_
               map_mul' := fun _ _ => ?_
               map_add' := fun _ _ => ?_ }, rfl⟩,
      fun _ _ r => (strictMono_mass hw).monotone (hp.mono r)⟩
    all_goals simp only [exps,hp.zero,hp.one,hp.add,hp.mul,madd,mass_add,mass_bot hw.ne',mass_zero]
    all_goals rfl

theorem logs_mem_iff [Nonempty X] (h : SpectralGeometry)
    (hw : 0 < w) (φ : Test X K → ℝ≥0) :
    logs w φ ∈ spectrum X K w ↔ φ ∈ ordinarySpectrum X K := by
  rw [← h.exps_mem_iff hw, exps_logs hw]

theorem ordinarySpectrum_compact [Nonempty X] (h : SpectralGeometry) :
    IsCompact (ordinarySpectrum X K) := by
  have e : ordinarySpectrum X K = exps 1 '' spectrum X K 1 := by
    ext φ
    exact ⟨fun hφ => ⟨_, (h.logs_mem_iff one_pos φ).mpr hφ, exps_logs one_pos φ⟩,
      by rintro ⟨p,hp,rfl⟩; exact (h.exps_mem_iff one_pos p).mpr hp⟩
  rw [e]
  exact (h.compact ..).image (continuous_exps one_pos)

theorem ordinarySpectrum_compare [Nontrivial X] (h : SpectralGeometry)
    (x y : Test X K) (hlt : ∀ φ ∈ ordinarySpectrum X K, φ x < φ y) :
    ∃ m : ℕ, ∀ n : ℕ, Test.Restricts .trivial ((m : Test X K) * y ^ n) (x ^ n) :=
  h.compare one_pos (fun p hp => (strictMono_mass one_pos).lt_iff_lt.mp
    (hlt _ ((h.exps_mem_iff one_pos p).mpr hp)))

end SpectralGeometry

end OAI.NumberTheory.Langlands.Tensor
