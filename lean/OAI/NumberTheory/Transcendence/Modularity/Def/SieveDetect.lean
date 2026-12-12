module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInvolutions
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc

/-!
# Detecting radicals on auxiliary primes (modularity)

If local roots exist frequently in the sieve, we show global roots x are
fixed by Ω = ker(projective, cyclotomic):
* For any probe g with projective order dividing r, gʳ fixes x by a
  Frobenius approximation argument.
* Varying by Ω, get conjugation constraints on the Kummer character.
  With the probe pair from Involutions they force the character trivial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Sieving

open Arith Local Filter

variable {p : Nat.Primes} {ρ : Res p}
variable {E : IntermediateField ℚ ℂ} [NumberField E]

def HasRoots (u : E) (n : ℕ) (q : Nat.Primes) : Prop :=
  ∀ v : PPlace E q, ∃ y : v.place.Completionˣ, y.val ^ n = algebraMap E _ u

-- Compare CFT.Kummer.symbol_local, but the root of unity need not be over E.
open CFT.Kummer in
private lemma local_fix {q : Nat.Primes} {n : ℕ} [NeZero n] {u : E} {x ζ : qbar}
    (hr : HasRoots u n q) (hn : x ≠ 0) (hx : x ^ n = inclQbar E u)
    (ι : qbar →+* Qpbar q) (f : GQp q) (hf : resQ ι f ∈ GK E)
    (hz : IsPrimitiveRoot ζ n) (h : resQ ι f ζ = ζ) :
    resQ ι f x = x := by
  obtain ⟨y,hy⟩ := hr (pPlace E ι)
  have he : (ι x)^n = (localMap E ι y.val)^n := by
    erw [← map_pow, hx, ← map_pow, ← localMap_algebra]
    exact congrArg _ hy.symm
  have ny := (map_ne_zero (localMap E ι)).mpr y.ne_zero
  apply ι.injective
  rw [resQ_apply, ← div_eq_one_iff_eq ((map_ne_zero ι).mpr hn)]
  have hz' : f (ι ζ) = ι ζ := by rw [← resQ_apply, h]
  refine (ratio_eq (hz.map_of_injective ι.injective) f.toRingEquiv.toRingHom hz' ny he).trans ?_
  exact (div_eq_one_iff_eq ny).mpr (fix_localMap ι y.val hf)

variable {d : ℕ} {x : qbar}

lemma fixes_roots {g : GQ} (h : cycQ p g = 1) (hx : x ^ p.val ^ d = 1) : g x = x := by
  rw [cycQ_spec p g hx, h, ← map_one (cycQ p), ← cycQ_spec p _ hx]; rfl

private lemma pow_fix {u : E}
    (freq : ∃ᶠ Q in Enforce ρ, ∀ q ∈ Q, HasRoots u (p.val ^ d) q)
    (hn : x ≠ 0) (hx : x ^ p.val ^ d = inclQbar E u)
    {g : GQ} (test : Test ρ g) (cy : cycQ p g = 1)
    {r : ℕ} (mem : g ^ r ∈ GK E) :
    (g ^ r) x = x := by
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar (p.val ^ d)
  have a : ∀ᶠ s in nhds g,
      (s^r) x = (g^r) x ∧ (s^r) ζ = (g^r) ζ ∧ s^r ∈ GK E :=
    ((continuous_pow r).tendsto g).eventually
      ((eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) _).and
        ((eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic ζ) _).and
          ((isOpen_GK E).mem_nhds mem)))
  obtain ⟨U,sub,op,gu⟩ := mem_nhds_iff.mp a
  have demand : Demand ρ U := ⟨op,g,gu,test,cy⟩
  obtain ⟨Q,hr,q,hq,t,hit⟩ := (freq.and_eventually demand.enforce).exists
  let ι := (embed q).comp t⁻¹.toRingEquiv.toRingHom
  have e : t * FrobQ q * t⁻¹ = resQ ι (Frob q) := by
    rw [resQ_pre, inv_inv]
    rfl
  rw [e] at hit
  obtain ⟨ex,ez,em⟩ := sub hit
  rw [← map_pow] at ex ez em
  rw [← ex]
  exact local_fix (hr q hq) hn hx ι _ em hz (ez.trans
    (fixes_roots (p := p) (by rw [map_pow,cy,one_pow]) hz.pow_eq_one))

abbrev omegaGroup (ρ : Res p) : Subgroup GQ :=
  (cycQ p).ker ⊓ (proj ρ).ker

/-- Character on Ω (unbundled). -/
def delta (x : qbar) (a : GQ) : qbar := a x / x

lemma delta_eq_one (hn : x ≠ 0) {a : GQ} : delta x a = 1 ↔ a x = x :=
  div_eq_one_iff_eq hn

lemma delta_mul (hn : x ≠ 0) (a b : GQ) :
    delta x (a*b) = delta x a * a (delta x b) := by
  rw [delta, delta, delta, map_div₀, AlgEquiv.mul_apply]
  field_simp [show a x ≠ 0 from (map_ne_zero _).mpr hn]

lemma delta_pow (hn : x ≠ 0) (a : GQ) {n : ℕ} (h : a (x ^ n) = x ^ n) :
    delta x a ^ n = 1 := by
  rw [delta, div_pow, ← map_pow, h, div_self (pow_ne_zero _ hn)]

private def word (a g : GQ) (i : ℕ) := (a*g)^i * (g^i)⁻¹

private lemma word_mem {a : GQ} (ha : a ∈ omegaGroup ρ) (g : GQ) (i : ℕ) :
    word a g i ∈ omegaGroup ρ := by
  obtain ⟨ha,ha'⟩ : cycQ p a = 1 ∧ proj ρ a = 1 := ha
  constructor <;> simp [word, ha, ha']

/-- If local roots are not excluded, a global root is fixed by Ω. -/
lemma detect_root (good : ρ.Good) (le : (proj ρ).ker ≤ GK E) {u : E}
    (freq : ∃ᶠ Q in Enforce ρ, ∀ q ∈ Q, HasRoots u (p.val ^ d) q)
    (hn : x ≠ 0) (hx : x ^ p.val ^ d = inclQbar E u) :
    ∀ a ∈ omegaGroup ρ, a x = x := by
  have power (a : GQ) (ha : a ∈ omegaGroup ρ) : delta x a ^ p.val ^ d = 1 :=
    delta_pow hn _ (by rw [hx]; exact apply_inclQbar E ⟨a, le ha.2⟩ u)

  -- Vary probe by Ω; word on each probe tests trivial.
  have test {g r} (probe : Probe ρ r g) (a : GQ) (ha : a ∈ omegaGroup ρ) :
      delta x (word a g r) = 1 := by
    have fixed (s) (cy : cycQ p s = 1) (pr : proj ρ s = proj ρ g) :
        (s^r) x = x :=
      pow_fix freq hn hx (probe.test_of cy pr) cy (le (by
        rw [MonoidHom.mem_ker, map_pow, pr, ← map_pow, probe.power]))
    have fi := fixed (a*g) (by rw [map_mul, (cycQ p).mem_ker.mp ha.1, one_mul, probe.cyc])
      (by rw [map_mul, (proj ρ).mem_ker.mp ha.2, one_mul])
    apply (delta_eq_one hn).mpr
    have e : word a g r * g^r = (a*g)^r := inv_mul_cancel_right _ _
    rwa [← e, AlgEquiv.mul_apply, fixed g probe.cyc rfl] at fi

  have norm : (omegaGroup ρ).Normal := inferInstance
  have succ (g a : GQ) (ha : a ∈ omegaGroup ρ) (i : ℕ) :
      delta x (word a g (i+1)) =
        delta x a * delta x (g * word a g i * g⁻¹) := by
    rw [show word a g (i+1) = a * (g * word a g i * g⁻¹) by unfold word; group,
      delta_mul hn, fixes_roots (p := p) ha.1
        (power _ (norm.conj_mem _ (word_mem ha g i) g))]

  -- Involution anti-invariance.
  have anti {g} (probe : Probe ρ 2 g) (a : GQ) (ha : a ∈ omegaGroup ρ) :
      delta x (g*a*g⁻¹) = (delta x a)⁻¹ := by
    have h := test probe a ha
    rw [succ g a ha 1, show word a g 1 = a by simp [word]] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  obtain ⟨g,h,r,left,right,nd,both⟩ := probe_pair good
  have invariant (a : GQ) (ha : a ∈ omegaGroup ρ) :
      delta x (g*h*a*(g*h)⁻¹) = delta x a := by
    rw [show g*h*a*(g*h)⁻¹ = g*(h*a*h⁻¹)*g⁻¹ by group,
      anti left _ (norm.conj_mem _ ha h), anti right a ha, inv_inv]

  intro a ha
  have eval (i : ℕ) : delta x (word a (g*h) i) = delta x a ^ i := by
    induction i with
    | zero => simp [word, delta, hn]
    | succ i ih =>
      rw [succ _ _ ha, invariant _ (word_mem ha _ _), ih, pow_succ']
  have testGH := test both a ha
  rw [eval] at testGH
  have cop := (p.2.coprime_iff_not_dvd.mpr nd).pow_left d
  apply (delta_eq_one hn).mp
  rw [← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (power a ha))
    (orderOf_dvd_of_pow_eq_one testGH))

end OAI.NumberTheory.Transcendence.Modularity.Def.Sieving
