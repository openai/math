module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GLocal
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs

/-!
# Cuspidal vectors under the maximal compact

In a smooth representation of GL₂(ℤ_q), isolate the subspace on which averaging
over N(ℤ_q) kills all translates. For convenience the definition via geometric sums
makes sense in arbitrary (even nonsmooth) representations, and commutes with taking
subrepresentations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.LLC

def up (q : Nat.Primes) : GLq.K q := ⟨GLq.n q 1, by simp⟩

lemma up_val (q : Nat.Primes) : (up q).val = GLq.n q 1 := rfl

variable {q : Nat.Primes} (V : Rep ℂ (GLq.K q)) (W : Rep ℂ (GLq.K q))

lemma up_sum_zero_of_dvd {v : V} {n m : ℕ}
    (h : ∑ i ∈ Finset.range n, V.ρ (up q ^ i) v = 0) (d : n ∣ m) :
    ∑ i ∈ Finset.range m, V.ρ (up q ^ i) v = 0 := by
  obtain ⟨r,rfl⟩ := d
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [zero_add, pow_add, map_mul, Module.End.mul_apply, ← map_sum, h, map_zero]

def Ksup : Submodule ℂ V where
  carrier := {v | ∀ k, ∃ m : ℕ, m ≠ 0 ∧ ∑ i ∈ Finset.range m, V.ρ (up q ^ i) (V.ρ k v) = 0}
  zero_mem' k := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    intro x y hx hy k
    obtain ⟨n, hn, hx'⟩ := hx k
    obtain ⟨m, hm, hy'⟩ := hy k
    refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [up_sum_zero_of_dvd V hx' (dvd_mul_right ..), up_sum_zero_of_dvd V hy' (dvd_mul_left ..)]
    exact zero_add _
  smul_mem' := by
    intro c x hx k
    obtain ⟨m, hm, hx'⟩ := hx k
    refine ⟨m,hm, ?_⟩
    simp only [map_smul, ← Finset.smul_sum, hx', smul_zero]

lemma mem_Ksup {v : V} :
    v ∈ Ksup V ↔
    ∀ k, ∃ m : ℕ, m ≠ 0 ∧ ∑ i ∈ Finset.range m, V.ρ (up q ^ i) (V.ρ k v) = 0 := Iff.rfl

lemma Ksup.act (g : GLq.K q) {v : V} (h : v ∈ Ksup V) : V.ρ g v ∈ Ksup V := by
  intro k
  simpa only [map_mul, Module.End.mul_apply] using h (k*g)

lemma Ksup.up_sum {v : V} (h : v ∈ Ksup V) :
    ∃ m : ℕ, m ≠ 0 ∧ ∑ i ∈ Finset.range m, V.ρ (up q ^ i) v = 0 := by
  simpa only [map_one, Module.End.one_apply] using h 1

lemma Ksup.map' (f : V →ₗ[ℂ] W) (comm : ∀ k v, f (V.ρ k v) = W.ρ k (f v))
    {v : V} (h : v ∈ Ksup V) :
    f v ∈ Ksup W := by
  intro k
  obtain ⟨m,h1,h2⟩ := h k
  refine ⟨m,h1,?_⟩
  simp only [← comm, ← map_sum, h2, map_zero]

lemma Ksup.reflect' (f : V →ₗ[ℂ] W) (comm : ∀ k v, f (V.ρ k v) = W.ρ k (f v))
    (inj : Function.Injective f)
    {v : V} (h : f v ∈ Ksup W) : v ∈ Ksup V := by
  intro k
  obtain ⟨m,h1,h2⟩ := h k
  refine ⟨m,h1,inj ?_⟩
  simpa only [map_sum, comm, map_zero] using h2

lemma Ksup.map (f : V.Hom' W)
    {v : V} (h : v ∈ Ksup V) : f v ∈ Ksup W :=
  Ksup.map' V W f.toLinearMap (f.isIntertwining _ _) h

lemma Ksup.reflect (f : V.Hom' W) (inj : Function.Injective f)
    {v : V} (h : f v ∈ Ksup W) : v ∈ Ksup V :=
  Ksup.reflect' V W f.toLinearMap (f.isIntertwining _ _) inj h

/-- Every map invariant under `up` kills the subspace. -/
lemma Ksup.ann {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (f : V →ₗ[ℂ] Z) (inv : ∀ v, f (V.ρ (up q) v) = f v)
    {v : V} (h : v ∈ Ksup V) : f v = 0 := by
  obtain ⟨m, hm, hm'⟩ := Ksup.up_sum V h
  have hx (i : ℕ) : f (V.ρ (up q ^ i) v) = f v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', map_mul, Module.End.mul_apply, inv, ih]
  have : (m : ℂ) • f v = 0 := by
    simpa only [map_sum, hx, Finset.sum_const, Finset.card_range, map_zero, Nat.cast_smul_eq_nsmul] using congrArg f hm'
  exact (smul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hm)

end OAI.NumberTheory.Transcendence.Modularity.LLC
