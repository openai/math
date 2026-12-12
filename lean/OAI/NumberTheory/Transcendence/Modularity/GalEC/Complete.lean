module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Pair
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Statement
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Weak
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgSpec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
import OAI.NumberTheory.Transcendence.Modularity.Seed.Ports
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Arithmetic completion of weak modularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local Filter
open MixedTate.Modular.Weight
open GLq

variable {p q : Nat.Primes} {f : NF 0}

lemma eps_good (ht : f.eps = 1) (hg : f.Good q) : f.eps (q.val) = 1 := by
  rw [ht]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
    (q.2.coprime_iff_not_dvd.mpr hg))

lemma eps_bad (hb : ¬ f.Good q) : f.eps (q.val) = 0 :=
  f.eps.map_nonunit (fun hu => hb (q.2.coprime_iff_not_dvd.mp
    ((ZMod.isUnit_iff_coprime _ _).mp hu)))

lemma eps_trivial (h : ∀ᶠ q : Nat.Primes in cofinite, f.eps q.val = 1) :
    f.eps = 1 := by
  ext x
  have hfinite : {q : Nat.Primes | f.eps q.val ≠ 1}.Finite := h
  rw [MulChar.one_apply x.isUnit]
  by_contra hn
  exact Nat.infinite_setOfPred_prime_and_eq_mod x.isUnit
    ((hfinite.image Subtype.val).subset (by
      rintro q ⟨hq,e⟩
      exact ⟨⟨q,hq⟩, show f.eps q ≠ 1 by rw [e]; exact hn, rfl⟩))

def nfPair (f : NF 0) (q : Nat.Primes) : ℂ × ℂ :=
  (f.a q.val, q.val * f.eps q.val)

lemma nf_euler (f : NF 0) {t d : Nat.Primes → ℂ}
    (h : ∀ p, nfPair f p = (t p,d p)) (n : ℕ) :
    f.a n = euler t d n := by
  have : (⟨f.a,f.a_zero⟩ : ArithmeticFunction ℂ) = euler t d := by
    refine (eq_euler_iff ..).mpr ⟨f.a_one, fun p k => ?_⟩
    obtain ⟨ht,hd⟩ := Prod.mk.inj (h p)
    rw [← ht,← hd]
    simpa only [zero_add,pow_one] using! f.prime_coeff p.2 k
  exact DFunLike.congr_fun this n

section

variable [Packets] [GLq.Theory] {rho : NF 0 → GR GQ ℂ}

lemma fits_form_good (hr : Attached₂ p rho) (hne : q ≠ p)
    (ht : f.eps = 1) (hg : f.Good q) :
    Recipe.Fits ((rho f).loc q).tr (nfPair f q) := by
  have hf : ((rho f).loc q).tr (Frob q) = f.a q.val :=
    hr.trace_frob f hne hg
  rw [nfPair, eps_good ht hg, mul_one, ← hf]
  refine .good (fun g h => ?_) ?_
  · rw [GR.tr, hr.unram f hne hg _ h]
    simp
  · obtain ⟨_,_,ps,u⟩ := (Spherical.k_iff (f.generic q)).mp ((f.good_iff q).mp hg)
    obtain ⟨t,s⟩ := f.satake hg (.inl ps)
    have hs : f.S q = 1 := by rw [Newform.S, eps_good ht hg, pow_zero, mul_one]
    rw [hf, ← Newform.T, t]
    simpa only [← s,hs,mul_one] using Spherical.gap (f.generic q) ps u

open Seed

lemma st_of_unip (hr : Attached₂ p rho) (hne : q ≠ p)
    (ht : f.eps = 1) (hb : ¬ f.Good q) (hu : Recipe.Unip ((rho f).loc q).tr) :
    ∃ χ, IsSt (f.loc q) χ ∧ iner q χ = 1 := by
  have hc := hr.compat f hne
  have hd (g) (h : g ∈ inertia q) : (((rho f).loc q).det g).val = 1 := by
    rw [hc.det (Packets.central_triv_loc f ht q) (inertia_art h)]
    simp [← iner_apply]
  have hm : Mild ((rho f).loc q) := fun g h => by rw [hu g h, hd g h, one_add_one_eq_two]
  obtain ⟨α,β,hp⟩ := mild_hasParam hr hne hm
  have hv (u : ℤ_[q]ˣ) : iner q α u = 1 ∧ iner q β u = 1 := by
    have := mild_pair hc hm hp (art_uq_mem u) (isArt_art _)
    rw [hd _ (art_uq_mem _), or_self] at this
    exact this
  have hα : iner q α = 1 := by ext u; exact (hv u).1
  have hβ : iner q β = 1 := by ext u; exact (hv u).2
  rcases hp with ps|st
  · exact (hb ((f.good_iff q).mpr ((Spherical.k_iff (f.generic q)).mpr
      ⟨α,β,ps,hα,hβ⟩))).elim
  · exact ⟨α,st.1,hα⟩

lemma fits_form (hr : Attached₂ p rho) (hne : q ≠ p)
    (ht : f.eps = 1) :
    Recipe.Fits ((rho f).loc q).tr (nfPair f q) := by
  by_cases hg : f.Good q
  · exact fits_form_good hr hne ht hg
  rw [nfPair, eps_bad hg, mul_zero]
  obtain ⟨hs,hn⟩ := Packets.euler_bad f ht q hg
  by_cases h : ∃ χ, IsSt (f.loc q) χ ∧ iner q χ = 1
  · obtain ⟨χ,st,hu⟩ := h
    rw [hs χ st hu]
    have hc := hr.compat f hne
    have hp : HasParam (f.loc q) χ (χ / ν q) := .inr ⟨st,rfl⟩
    refine .mul (fun g h => ?_) ?_ ?_
    · rw [hc.trace hp (inertia_art h)]
      simp [← iner_apply, hu, one_add_one_eq_two]
    · have hχ := (hc.det_param hp (prime_art q)).symm.trans
        (hc.det (Packets.central_triv_loc f ht q) (prime_art q))
      rw [SmChar.div_apply, ← mul_div_assoc, div_left_inj' ((ν q).ne_zero _)] at hχ
      exact (sq _).trans hχ
    · rw [hc.trace hp (prime_art q)]
      simp
      ring
  · rw [hn h]
    exact .additive (fun hu => h (st_of_unip hr hne ht hg hu))

end

variable (E : EC ℚ)

abbrev Match (f : NF 0) : Prop :=
  ∀ᶠ q : Nat.Primes in cofinite, f.a q.val = (E.a q : ℂ)

lemma traces_match (G : GoodTheory) [FrobeniusDensity]
    (b : E.Frame p) {rho} (hr : Attached₂ p rho) (h : E.Match f) (g : GQ) :
    (rho f).tr g = (ιp p) (algebraMap ℤ_[p] (Qpbar p) ((E.rho b).tr g)) := by
  have e : ((rho f).map (ιp p).symm.toRingHom).tr =
      ((E.rho b).map (algebraMap ℤ_[p] (Qpbar p))).tr := by
    refine Seed.traces_eq (hr.continuous f)
      (GR.continuous_map (G.continuous b) (continuous_algebraMap ..)) ?_
    filter_upwards [eventually_cofinite_ne p, h, f.good_cofinite, G.eventually b]
      with q hne ha hg he
    rw [GR.tr_map, GR.tr_map, hr.trace_frob f hne hg, Newform.T, ha, he.2, map_intCast, map_intCast]
  have := congrFun e g
  rw [GR.tr_map, GR.tr_map] at this
  rw [← this]; exact ((ιp p).apply_symm_apply _).symm

variable [FrobeniusDensity] [Packets] [GLq.Theory] [DelTwo]

lemma pair_match (G : GoodTheory) (P : PairTheory)
    (h : E.Match f) (ht : f.eps = 1) (q : Nat.Primes) :
    nfPair f q = (((pair E.1 q).1, (pair E.1 q).2) : ℂ × ℂ) := by
  obtain ⟨p,hne,hp⟩ : ∃ p : Nat.Primes, q ≠ p ∧ (p.val = 2 ∨ p.val = 5) := by
    by_cases hq : q.val = 2
    · exact ⟨⟨5,by decide⟩, fun e => by simp [e] at hq, .inr rfl⟩
    · exact ⟨⟨2,by decide⟩, fun e => hq (e ▸ rfl), .inl rfl⟩
  obtain ⟨rho,hr⟩ := DelTwo.exists_rho p
  obtain ⟨b⟩ := G.frame E p
  refine (fits_form hr hne ht).unique ?_
  let i := (ιp p).toRingHom.comp (algebraMap ℤ_[p] (Qpbar p))
  have hi : Function.Injective i := (ιp p).injective.comp
    ((algebraMap ℚ_[p] (Qpbar p)).injective.comp (IsFractionRing.injective ..))
  rw [show ((rho f).loc q).tr = i ∘ ((E.rho b).tr ∘ loc q) from
    funext fun _ => traces_match E G b hr h _]
  simpa only [map_intCast] using (P E b hne hp).map i hi

theorem assemblyStepComplete (G : GoodTheory) (P : PairTheory) (W : WeakTheorem) :
    ModularityTheorem := by
  intro M hM
  let E : EC ℚ := ⟨M⟩
  obtain ⟨g,hg⟩ := W E
  let f : NF 0 := two.symm g
  have ht : f.eps = 1 := eps_trivial (hg.mono fun _ h => h.2)
  refine ⟨g,ht, fun n => ?_⟩
  rw [LFunction_eq]
  change f.a n = (Int.castRingHom ℂ) _
  rw [map_euler]
  have h : E.Match f := hg.mono fun _ h => h.1
  exact nf_euler f (pair_match E G P h ht) n

end OAI.NumberTheory.Transcendence.Modularity.EC
