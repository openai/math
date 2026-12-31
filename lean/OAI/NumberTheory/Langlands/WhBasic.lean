module

public import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Basic lemmas on Whittaker functions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
  {ψ : AddCharacter K} {π σ : SmRep (MGL n K)}

open Filter Topology

lemma whFn_ρ (L : wh ψ π) (g : MGL n K) (v : π) :
    whFn L (π.ρ g v) = fun x => whFn L v (x * g) := by
  funext x; rw [whFn_apply, whFn_apply, π.ρ_mul]

variable {W : MGL n K → ℂ}

@[elab_as_elim]
lemma Whittaker_induction_on {P : (MGL n K → ℂ) → Prop} (h : W ∈ Whittaker ψ π)
    (coeff : ∀ (L : wh ψ π) (v : π), P (whFn L v)) (zero : P 0)
    (add : ∀ W V, P W → P V → P (W + V))
    (smul : ∀ (c : ℂ) W, P W → P (c • W)) : P W :=
  Whittaker_induction coeff zero (add _ _) (fun c _ => smul c _) h

private lemma tend (g : MGL n K) : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
  simpa using (show Continuous (g⁻¹ * ·) by fun_prop).tendsto g

lemma Whittaker_right_lc (h : W ∈ Whittaker ψ π) :
    IsLocallyConstant (fun g x => W (x * g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun g => ((tend g).eventually (Whittaker_smooth h)).mono fun _ hh =>
    funext fun x => by simpa [mul_assoc] using hh (x * g)

lemma comp_wh (f : π.Hom σ) {L} (h : L ∈ wh ψ σ) :
    L.comp f.toLinearMap ∈ wh ψ π := by
  intro u hu v
  simp only [LinearMap.comp_apply, SmRep.Hom.coe_toLinearMap, f.comm, h u hu]

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.whittaker_eq (h : π.IsIso σ) (ψ : AddCharacter K) :
    Whittaker ψ π = Whittaker ψ σ :=
  Whittaker_congr h

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.wh_eq_bot_iff (h : π.IsIso σ) (ψ : AddCharacter K) :
    wh ψ π = ⊥ ↔ wh ψ σ = ⊥ := by
  rw [← Whittaker_eq_bot_iff, h.whittaker_eq, ← Whittaker_eq_bot_iff]

end OAI.NumberTheory.Langlands.BZ
