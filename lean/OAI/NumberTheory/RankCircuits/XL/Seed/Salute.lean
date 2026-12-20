module

public import OAI.NumberTheory.RankCircuits.XL.North.Pole
import OAI.NumberTheory.RankCircuits.XL.Auto.Hat
import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Topology Filter

@[no_expose]
def salute (n : ℕ) [NeZero n] : GQ →* (ZMod n)ˣ :=
  (Auto.UnitHat.res n).comp cyclHat

variable (n : ℕ) [NeZero n]

def locked : Finset Nat.Primes := (Nat.primeFactors n).attach.image
  (fun p ↦ (⟨p.val,Nat.prime_of_mem_primeFactors p.prop⟩ : Nat.Primes))

lemma mem_locked {p : Nat.Primes} : p ∈ locked n ↔ p.val ∣ n := by
  rw [locked, Finset.mem_image]
  constructor
  · rintro ⟨q,-,rfl⟩
    exact (Nat.mem_primeFactors.mp q.prop).2.1
  · exact fun h ↦ ⟨⟨p.val,Nat.mem_primeFactors.mpr ⟨p.prop,h,NeZero.ne n⟩⟩,
      Finset.mem_attach .., rfl⟩

lemma locked_prime (p : Nat.Primes) : locked p.val = {p} := by
  ext q
  rw [mem_locked, Finset.mem_singleton, Nat.prime_dvd_prime_iff_eq q.prop p.prop]
  exact Subtype.ext_iff.symm

lemma continuous_salute : Continuous (salute n) :=
  (Auto.UnitHat.continuous_res n).comp continuous_cyclHat

lemma salute_prime (p : Nat.Primes) : salute p.val = cycl₁ p :=
  DFunLike.ext _ _ fun g ↦ Auto.UnitHat.res_prime p (cyclHat g)

lemma salute_ball :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : GQ) (a : ℤ),
      (∀ p ∈ locked n, ‖(cycl p g : ℤ_[p]) - a‖ ≤ r) →
      (salute n g : ZMod n) = a := by
  let f (p : Nat.Primes) := Auto.residue p (n.factorization p.val)
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ locked n,
      ∀ x : ℤ_[p], ‖x‖ ≤ r → f p x = 0 := by
    refine (Finset.eventually_all _).mpr fun p _ ↦ ?_
    have c : Continuous (f p) := continuous_toZModPow _
    have e : ∀ᶠ x in 𝓝 0, f p x = 0 :=
      c.continuousAt.eventually (show ∀ᶠ x in 𝓝 (f p 0), x = 0 by simp)
    obtain ⟨t,pos,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
    exact ((ge_mem_nhds pos).filter_mono nhdsWithin_le_nhds).mono
      fun _ le x hx ↦ h (by simpa using hx.trans le)
  obtain ⟨r,pos,h⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin) ev).exists
  refine ⟨r,pos,fun g a small ↦ ?_⟩
  change Auto.ZHat.res n _ = _
  rw [← map_intCast (Auto.ZHat.res n),Auto.ZHat.res_eq_iff]
  intro p
  rw [Pi.intCast_apply]
  by_cases hp : p ∈ locked n
  · exact sub_eq_zero.mp (by rw [← map_sub]; exact h p hp _ (small p hp))
  · rw [mem_locked] at hp
    rw [Nat.factorization_eq_zero_of_not_dvd hp]
    have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

lemma salute_int (g : GQ) (a : ℤ)
    (h : ∀ p ∈ locked n, (cycl p g : ℤ_[p]) = a) :
    (salute n g : ZMod n) = a :=
  let ⟨_,pos,f⟩ := salute_ball n
  f g a (fun p hp ↦ by simpa [h p hp] using pos.le)

lemma salute_inertia {p : Nat.Primes} (h : p ∉ locked n) {g : GLoc p} (hg : g ∈ inertia p) :
    salute n (loc p g) = 1 := Units.ext <| by
  simpa using salute_int n (loc p g) 1
    (fun q hq ↦ by rw [cycl_unram (ne_of_mem_of_not_mem hq h) hg]; simp)

lemma salute_frob {p : Nat.Primes} (h : p ∉ locked n) :
    (salute n (loc p (frob p)) : ZMod n) = p := by
  simpa using salute_int n (loc p (frob p)) p.val
    (fun q hq ↦ by rw [cycl_frob (ne_of_mem_of_not_mem hq h)]; simp)
