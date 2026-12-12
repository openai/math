module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich

/-!
# Continuous ℓ-adic lifts of slots

Stability as in MumfordTate.Realization.Etale.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix Arith.Local

variable {I Γ G : Type*} [Group Γ] [TopologicalSpace Γ]
variable (p : Nat.Primes) (i : G → I) (f : G → Γ)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

def Lifts : RSys.Pred ⊤ I :=
  fun {n} _ _ X => ∃ ρ : Γ →* GL n ℚ_[p], Continuous ρ ∧
    ∀ g, GeneralLinearGroup.map (stdEmb p) (ρ (f g)) = X.T (i g)


lemma lifts_subquotient (hf : Function.Surjective f)
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys ⊤ I n} {Y : RSys ⊤ I m}
    (h : Lifts p i f Y) (hxy : X.Subquotient Y) : Lifts p i f X := by
  obtain ⟨ρ, hc, hρ⟩ := h
  obtain ⟨A, B, hs⟩ := hxy.exists_sandwich_T
  let v (g : Γ) := A.map (algebraMap ℚ ℚ_[p]) * (ρ g).val * B.map (algebraMap ℚ ℚ_[p])
  have hv g : (v (f g)).map (stdEmb p) = (X.T (i g)).val := by
    unfold v
    rw [Matrix.map_mul, Matrix.map_mul, RSys.map_map_rat, RSys.map_map_rat, hs, ← hρ]
    rfl
  have inj := Matrix.map_injective (m := n) (n := n) (stdEmb p).injective
  let u : Γ →* Matrix n n ℚ_[p] :=
    { toFun := v
      map_one' := inj <| by
        obtain ⟨g, hg⟩ := hf 1
        beta_reduce
        rw [← hg, hv, hxy.T_one (by rw [← hρ, hg, map_one, map_one])]
        simp
      map_mul' := fun x y => inj <| by
        obtain ⟨g, rfl⟩ := hf x
        obtain ⟨g', rfl⟩ := hf y
        obtain ⟨z, hz⟩ := hf (f g * f g')
        beta_reduce
        rw [← hz, hv, Matrix.map_mul, hv, hv,
          hxy.T_mul (i := i g) (j := i g') (k := i z)
            (by rw [← hρ, ← hρ, ← hρ, hz, map_mul, map_mul])]
        rfl }

  refine ⟨u.toHomUnits, Units.continuous_iff.mpr ⟨?_, ?_⟩, fun g => Units.ext (hv g)⟩
  · change Continuous v
    exact (continuous_const.matrix_mul (Units.continuous_val.comp hc)).matrix_mul continuous_const
  · change Continuous (fun x => v x⁻¹)
    unfold v
    simp_rw [map_inv]
    exact (continuous_const.matrix_mul (Units.continuous_iff.mp hc).2).matrix_mul continuous_const

lemma lifts_closed (hf : Function.Surjective f) :
    RSys.Pred.TensorClosed (Lifts p i f) where
  unit := ⟨1, continuous_const, fun _ => map_one _⟩
  subquotient := by
    intro _ _ _ _ _ _ _ _
    exact lifts_subquotient p i f hf
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨ρ, hc, hρ⟩ ⟨τ, hc', hτ⟩
    refine ⟨glSum.comp (ρ.prod τ), continuous_glSum.comp (hc.prodMk hc'), fun g => ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.prod_apply, map_glSum, hρ, hτ]
    rfl
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨ρ, hc, hρ⟩ ⟨τ, hc', hτ⟩
    refine ⟨glTens.comp (ρ.prod τ), continuous_glTens.comp (hc.prodMk hc'), fun g => ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.prod_apply, map_glTens, hρ, hτ]
    rfl
  dual := by
    rintro _ _ _ _ ⟨ρ, hc, hρ⟩
    refine ⟨glDual.comp ρ, continuous_glDual.comp hc, fun g => ?_⟩
    rw [MonoidHom.comp_apply, map_glDual, hρ]
    rfl

variable {K : Type} [Field K] {s : K →+* ℂ}

lemma readable_closed : RSys.Pred.TensorClosed (@Readable K _ s) := by
  rw [RSys.Pred.tensorClosed_iff_generate_le]
  intro _ _ _ X h p L _ _ _ t ht
  obtain ⟨r, hr, he⟩ := restriction.2 t ht
  have sub : (@Readable K _ s : RSys.Pred _ _) ≤ Lifts p (LI.et p) r := by
    intro _ _ _ Y h
    obtain ⟨ρ, hρ, hc⟩ := h p L t ht
    exact ⟨ρ, hc, fun σ => (hρ σ _ (he σ)).symm⟩
  obtain ⟨ρ, hc, hρ⟩ := RSys.Pred.generate_le sub (lifts_closed p _ _ hr) _ _ _ X h
  refine ⟨ρ, fun σ τ e => ?_, hc⟩
  have : r σ = τ := AlgEquiv.ext (fun x => t.injective ((he σ x).symm.trans (e x)))
  rw [← this, hρ]

variable {n : Type} [DecidableEq n] [Fintype n] {X : Lens s n}

lemma Readable.mul (h : Readable X) (σ τ : GalAt s) :
    X.T (.et p (σ * τ)) = X.T (.et p σ) * X.T (.et p τ) := by
  obtain ⟨t, ht⟩ := exists_extension s (AlgebraicClosure K)
  obtain ⟨ρ, hρ, -⟩ := h p _ t ht
  obtain ⟨r, -, he⟩ := restriction.2 t ht
  rw [hρ _ _ (he _), hρ _ _ (he _), hρ _ _ (he _), map_mul, map_mul, map_mul]

noncomputable def Readable.rep (h : Readable X) : GalAt s →* GL n ℂ :=
  MonoidHom.mk' (fun σ => X.T (.et p σ)) (h.mul p)

lemma Reads.range {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]
    {t : L →+* ℂ} {ρ} (h : Reads X p t ρ) (ht : t.comp (algebraMap K L) = s) :
    Set.range (fun σ => X.T (.et p σ)) =
      Set.range (fun τ => GeneralLinearGroup.map (stdEmb p) (ρ τ)) := by
  obtain ⟨r, hr, he⟩ := restriction.2 t ht
  rw [← hr.range_comp]
  exact congrArg Set.range (funext fun σ => h σ _ (he σ))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
