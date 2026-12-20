module

public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw
public import OAI.NumberTheory.RankCircuits.XL.Auto.GammaCompat
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Finite generation and finite-image characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma sg_fg : Group.FG SG :=
  Group.fg_iff.mpr ⟨_,SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

instance (N : ℕ) [NeZero N] : Group.FG (GammaQ N) := by
  have := sg_fg
  let u : CongruenceSubgroup.Gamma N →* GammaQ N :=
    (sgQ.comp (Subgroup.subtype _)).codRestrict _ fun γ => (GammaQ_compat ..).mpr γ.property
  apply Group.fg_of_surjective (f := u)
  rintro ⟨x,h⟩
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ h
  exact ⟨⟨γ,(GammaQ_compat ..).mp h⟩,rfl⟩

lemma GammaQ_fg (N : ℕ) [NeZero N] : (GammaQ N).FG :=
  (Group.fg_iff_subgroup_fg _).mp inferInstance

lemma gamma_bound (p : Primes) {N : ℕ} (hN : N ≠ 0)
    (f : QG → Divs p)
    (h : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0 := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨s,e,hs⟩ := (Submonoid.fg_iff _).mp ((Subgroup.fg_iff_submonoid_fg _).mp (GammaQ_fg N))
  have m {x : QG} : x ∈ Submonoid.closure s ↔ x ∈ GammaQ N := by rw [e]; rfl
  have t : ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, (p.val ^ n : ℕ) • f x = 0 := by
    rw [hs.eventually_all]
    intro x _
    obtain ⟨n,hn⟩ := Divs.torsion p (f x)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, hn, smul_zero]
  obtain ⟨n,hn⟩ := t.exists
  use n
  intro x hx
  rw [← m] at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hn x hx
  | one =>
    have e : f 1 = 0 := by
      simpa using (h _ (Subgroup.one_mem _) _ (Subgroup.one_mem _)).symm
    rw [e, smul_zero]
  | mul x y hx hy a b => rw [h _ (m.mp hx) _ (m.mp hy), smul_add, a, b, add_zero]

lemma par_finite (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f : QG → Divs p} (hf : Par N f) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0 :=
  gamma_bound p h _ hf.mul

end OAI.NumberTheory.RankCircuits.XL.Auto
