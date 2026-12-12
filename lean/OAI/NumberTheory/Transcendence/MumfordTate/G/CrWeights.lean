module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrPure
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights

/-!
# Weight filtration and crystalline Frobenius

* Bounded degree from pure subquotients.
* A vector fixed by crystalline Frobenius belongs to W₀.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix Filter

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} {φ : Phi}

lemma CrBoundedDeg.of_pure (hx : X.Weights RI.hod) (hv : φ.ValidAt K)
    (hp : ∀ (w : ℤ) (m : FI) (Y : Sys K m), Y.Subquotient X →
      Y.PureWeight RI.hod w → Y.CrBoundedDeg φ) :
    X.CrBoundedDeg φ := by
  refine hx.induction (fun _ _ _ Y => Y.CrBoundedDeg φ) hp ?_
  intro _ _ _ _ _ _ _ _ _ hf hg _ _ he _ _ _ ha hc
  exact ha.of_exact hc hv hf hg he

lemma Weights.mem_W_zero_of_fixed [NumberField K]
    (hx : X.Weights RI.hod) (hv : φ.ValidAt K)
    (hp : ∀ (w : ℤ) (m : FI) (Y : Sys K m), Y.Subquotient X →
      Y.PureWeight RI.hod w → Y.CrPure φ w)
    (v : n → ℂ)
    (hf : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, (X.crBetti φ p ι).val *ᵥ v = v) :
    v ∈ X.W RI.hod 0 := by
  by_cases hn : v = 0
  · simp [hn]
  obtain ⟨w, hw, hw'⟩ := hx.exhausts.exists_min_W (ℂ ∙ v) (by simpa)
  rw [Submodule.span_singleton_le_iff_mem] at hw hw'
  obtain ⟨_, Y, i, hi, inj, hr, hy, hyw⟩ := hx.exists_sub w
  obtain ⟨m, Z, q, hq, hs, hk, _, hz⟩ := hy.exists_pure_quot hyw
  obtain ⟨u, hu⟩ := hr.ge hw

  change i *ᵥ u = v at hu
  have hne : q *ᵥ u ≠ 0 := fun e =>
    hw' (hi.map_W_le _ _ ⟨u, hk.le e, hu⟩)
  suffices w = 0 from this ▸ hw
  apply (hp w m Z (.of_mono_epi hi inj hq hs) hz).weight_zero_of_fixed hne
  filter_upwards [hf, hv] with p hf hv ι
  have hey : (Y.crBetti φ p ι).val *ᵥ u = u := inj (by
    rw [mulVec_mulVec, hi.crBetti_comm _ _ _ (hv ι), ← mulVec_mulVec, hu, hf])
  rw [mulVec_mulVec, ← hq.crBetti_comm _ _ _ (hv ι), ← mulVec_mulVec, hey]

end OAI.NumberTheory.Transcendence.Groups.RSys
