module
public import OAI.NumberTheory.ShaAV.Seed.SecPower
public import OAI.NumberTheory.ShaAV.AG.CI.Theory

/-!
# Interpolation and kernel in section coordinates
-/

public section

namespace SAV

open Submodule

variable {X : AV} [X.Standard] {r n l k : ℕ} {ι : Type} {f : ι → X → ℂ}

lemma AV.zeros_geo (X : AV) [X.Standard] (n l : ℕ) (f : ι → X → ℂ) :
    zeros (fun i => X.geo n l (f i)) = zeros f :=
  Set.ext fun _ => forall_congr' fun _ => X.geo_eq_zero ..

namespace CI.Bound

omit [X.Standard] in
private lemma interp (h : Bound X r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ X.sec n l)
    (tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i)))
    (hk : r * l ≤ k) :
    Interp X (n ^ 2 * l) (fun i => X.geo n l (f i)) (n ^ 2 * k) :=
  h (by positivity) hf tr (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hk)

lemma span_eval_sec (h : Bound X r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ X.sec n l)
    (tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i)))
    (hk : r * l ≤ k) {B : Set (X → ℂ)} (hB : X.sec n k ≤ span ℂ B) :
    span ℂ ((fun p (x : zeros f) => p x) '' B) = ⊤ := by
  have surj := (interp h hn hl hf tr hk).surj
  rw [X.zeros_geo] at surj
  let ev : (X → ℂ) →ₗ[ℂ] (zeros f → ℂ) := ⟨⟨fun p x => p x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change span ℂ (ev '' B) = ⊤
  rw [← map_span]
  refine top_unique fun a _ => ?_
  obtain ⟨p, hp, he⟩ := surj (fun x => X.normer n x ^ k * a x)
  obtain ⟨p, hp, rfl⟩ := X.exists_geo hp
  exact ⟨p, hB hp, funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (X.normer_ne_zero _ _)) (he x)⟩

/-- Kernel statement in a form that allows a chosen target spanning set. -/
lemma span_kernel_sec (h : Bound X r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ X.sec n l)
    (tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i)))
    (hk : r * l ≤ l + k) {B T : Set (X → ℂ)} (hB : X.sec n k ≤ span ℂ B)
    (hT : ∀ i, ∀ q ∈ B, f i * q ∈ T)
    {p : X → ℂ} (hp : p ∈ X.sec n (l + k)) (hz : ∀ x ∈ zeros f, p x = 0) :
    p ∈ span ℂ T := by
  have z : ∀ x ∈ zeros (fun i => X.geo n l (f i)), X.geo n (l + k) p x = 0 := by
    rw [X.zeros_geo]
    exact fun x hx => (X.geo_eq_zero ..).mpr (hz x hx)
  have hg := (interp h hn hl hf tr hk).kernel (X.mem_sec.mp hp) z
  rw [mul_add, Nat.add_sub_cancel_left] at hg
  suffices X.geo n (l + k) p ∈ (span ℂ T).map (X.geoLM n (l + k)) by
    obtain ⟨p', hp', he⟩ := this
    have : p' = p := (X.geoEquiv n (l + k)).injective he
    exact this ▸ hp'
  refine (span_le.mpr ?_) hg
  rintro _ ⟨i, q, hq, rfl⟩
  obtain ⟨q, hq, rfl⟩ := X.exists_geo hq
  rw [mul_comm, ← X.geo_mul]
  have hmul : span ℂ B ≤ (span ℂ T).comap (LinearMap.mulLeft ℂ (f i)) :=
    span_le.mpr fun a ha => subset_span (hT i a ha)
  exact ⟨_, hmul (hB hq), rfl⟩

lemma finite_sec (h : Bound X r) (hn : 0 < n) (hl : 0 < l)
    (hf : ∀ i, f i ∈ X.sec n l)
    (tr : X.Transverse (n ^ 2 * l) (fun i => X.geo n l (f i))) :
    (zeros f).Finite := by
  rw [← X.zeros_geo n l]
  exact (interp h hn hl hf tr le_rfl).finite

end CI.Bound
end SAV
