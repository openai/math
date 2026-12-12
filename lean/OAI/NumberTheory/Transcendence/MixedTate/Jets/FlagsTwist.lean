module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsRegular

/-! Twisting flags. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

open Groups

class TwistConstants (R : Type) [CommRing R] [Algebra ℂ R] [HasSigma R] : Prop where
  twist_alg (σ : GalC) (c : ℂ) : twist σ (algebraMap ℂ R c) = algebraMap ℂ R (σ c)

instance : TwistConstants ℂ := ⟨fun _ _ => rfl⟩

instance {ι : Type} {r : ℕ} : TwistConstants (Jet ι r) := ⟨Jet.twist_algebraMap⟩

variable {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] [HasSigma R]
  [TwistAdd R] [TwistMul R] [TwistConstants R]

variable {a : GLFlag g} {x : Flag g R}

theorem act_twist (h : Admissible a x) (σ : GalC) :
    Admissible (twist σ a) (twist σ x) ∧
      act (twist σ a) (twist σ x) = twist σ (act a x) :=
  act_map_general (twistRingEquiv σ).toRingHom
    (fun i j => TwistConstants.twist_alg σ (a i j)) h

theorem twist_act (h : Admissible a x) (σ : GalC) :
    twist σ (act a x) = act (twist σ a) (twist σ x) :=
  (act_twist h σ).2.symm

variable {H : Subgroup (GLFlag g)}

/-- To define the orbit over K, sufficient that any twist of x belongs to its orbit
(in the standard chart). -/
theorem definedOver_orbit {K : Type} [Field K] [Algebra K ℂ]
    (hH : DefinedOver K (H : Set (GLFlag g)))
    (hx : ∀ σ : GalC, Groups.Fixes σ K → twist σ x ∈ orbit 1 H x)
    (ha : IsRationalPoint K a) :
    DefinedOver K (orbit a H x) := by
  rintro σ hσ _ ⟨b,hb,db,rfl⟩
  obtain ⟨c,hc,dc,e⟩ := mem_orbit_one.mp (hx σ hσ)
  obtain ⟨d,he⟩ := act_twist db σ
  rw [twist_mul,ha σ hσ,← e] at d he
  refine ⟨_, H.mul_mem (hH σ hσ hb) hc, ?_⟩
  rw [← mul_assoc, ← he]; exact act_comp dc d

theorem rational_act {K : Type} [Field K] [Algebra K ℂ]
    (d : Admissible a x) (ha : IsRationalPoint K a) (hx : IsRationalPoint K x) :
    IsRationalPoint K (act a x) :=
  fun σ hσ => by rw [twist_act d, ha σ hσ, hx σ hσ]

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags
