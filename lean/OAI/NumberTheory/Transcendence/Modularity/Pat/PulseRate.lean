module

import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseRecord
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Counts
public import OAI.NumberTheory.Transcendence.Modularity.Pat.TraceDesc

/-!
# Uniform trace rate from the gap and finite testers

At fixed desired precision b, the weight-two rows relevant to any
trace (where the gap product is nonzero) lie in a single finite set.
These rows are forced to be old at the diamond primes. The unique
tester algebra on that finite set dictates a suitable nilpotence
power L, uniform in diamond level, weight, and test (with given
room).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


open IsLocalRing

variable {p : Primes}

theorem finite_deep (T : Type) [CommRing T] [Algebra ℤ_[p] T] [Module.Finite ℤ_[p] T]
    [IsLocalRing T] (b : ℕ) :
    ∃ n : ℕ, maximalIdeal T ^ n ≤ Ideal.span {(p.val : T)^b} := by
  have := IsNoetherianRing.of_finite ℤ_[p] T
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro I ⟨h,hI⟩
  have hp : (p.val : T) ∈ I := hI.mem_of_pow_mem b (h (Ideal.mem_span_singleton_self _))
  have he : I.comap (algebraMap ℤ_[p] T) = maximalIdeal _ := by
    apply le_antisymm
    · exact le_maximalIdeal Ideal.IsPrime.ne_top'
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap,map_natCast]
    exact hp
  have hm : (I.under ℤ_[p]).IsMaximal := by
    change (I.comap (algebraMap ℤ_[p] T)).IsMaximal
    rw [he]
    infer_instance
  exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under I hm)).ge

variable {ρ : Res p} (F : CoeffField p)
variable {I : Type}

/-- Say a smallness rate works on finite tester subalgebra A. -/
def Works (A : Subalgebra (integers F) (I → OBar p)) (b n : ℕ) : Prop :=
  (⨅ i, Ideal.comap ((Pi.evalAlgHom (integers F) _ i).comp A.val)
    (maximalIdeal (OBar p))) ^ n ≤ Ideal.span {(p.val : A)^b}

variable {r r' : Family ρ}

theorem works_tester [FiniteDimensional ℚ_[p] F] [Finite I] (hr : Attaches r)
    (f : I → Rows ρ) (b) :
    ∃ n, Works F (tester (integers F) (r ∘ f)) b n := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨0,le_of_eq (Subsingleton.elim ..)⟩
  change ∃ n : ℕ, tester.tiny (integers F) (r ∘ f) ^ n ≤ _
  have red : ∀ i, ((r ∘ f) i).reduceBar = ρ.toBar := fun _ => (hr _).reduce
  have := tester.isLocalRing (integers F) red
  have := tester.finite (integers F) (r := r ∘ f) (fun _ => (hr _).continuous)
  have : Module.Finite ℤ_[p] (tester (integers F) (r ∘ f)) := Module.Finite.trans (integers F) _
  rw [tester.tiny_eq_maximalIdeal _ red]
  exact finite_deep _ b

theorem tester_equal [FrobeniusDensity] (hr : Attaches r) (hr' : Attaches r')
    (f : I → Rows ρ) :
    tester (integers F) (r ∘ f) = tester (integers F) (r' ∘ f) := by
  unfold tester
  have et (i) : ((r ∘ f) i).tr = ((r' ∘ f) i).tr :=
    funext fun _ => (hr _).tr_unique (hr' _) _
  have ed (i) : ((r ∘ f) i).det = ((r' ∘ f) i).det :=
    DFunLike.ext _ _ (fun _ => (hr _).det_unique (hr' _) _)
  simp only [et,ed]

theorem uniform_works [FrobeniusDensity] [FiniteDimensional ℚ_[p] F] [Finite I]
    (f : I → Rows ρ) (b) :
    ∃ n, ∀ (r : Family ρ), Attaches r → Works F (tester (integers F) (r ∘ f)) b n := by
  by_cases h : ∃ r : Family ρ, Attaches r
  · obtain ⟨r,hr⟩ := h
    obtain ⟨n,hn⟩ := works_tester F hr f b
    exact ⟨n, fun _ hs => (tester_equal F hr hs f) ▸ hn⟩
  · exact ⟨0,fun r hr => (h ⟨r,hr⟩).elim⟩

variable {F} {Q : Finset Primes} {H : Subgroup GLAd}

theorem rate_of_works {b n} (f : I → Rows ρ)
    (hw : ∀ (r : Family ρ), Attaches r → Works F (tester (integers F) (r ∘ f)) b n)
    (cover : ∀ r : Family ρ, Attaches r → ∀ j ∈ flock ρ {(0,0)} H,
      (∀ q ∈ Q, (r j).gap q ≠ 0) → j ∈ Set.range f) :
    Rate F ρ Q b n H := by
  intro r hr x hx
  have hx' : tester.reindex _ r f x ∈ tester.tiny (integers F) (r ∘ f) ^ n :=
    (Ideal.pow_right_mono (tester.map_tiny_le _ f) n)
      (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx)
  obtain ⟨y',hy⟩ := Ideal.mem_span_singleton.mp (hw r hr hx')
  obtain ⟨y,rfl⟩ := tester.reindex_surjective (integers F) r f y'
  refine ⟨gapProd F r Q * y, fun j hj => ?_⟩
  rw [Algebra.smul_def,map_pow,map_natCast,mul_left_comm _ (gapProd F r Q),← mul_sub,map_mul]
  by_cases hc : ∀ q ∈ Q, (r j).gap q ≠ 0
  · obtain ⟨i,rfl⟩ := cover r hr j hj hc
    apply mul_eq_zero_of_right
    rw [← tester.eval_reindex,map_sub,map_mul,map_pow,map_natCast,hy,sub_self,map_zero]
  push Not at hc
  obtain ⟨q,hq,hg⟩ := hc
  rw [gapProd,map_prod,Finset.prod_eq_zero hq (by rw [tester.eval_gap,hg]),zero_mul]

def focus (B : Primes → ℕ) (Q : Finset Primes) (q : Primes) : Subgroup (GLq q) :=
  if q ∈ Q then GLq.I q else GLq.Kp q (B q)

def fieldBox (B : Primes → ℕ) (Q : Finset Primes) : Subgroup GLAd :=
  R.box GLq.K (focus B Q)

variable {B : Primes → ℕ}

theorem box_co (ha : ∀ᶠ q in cofinite, B q = 0) (Q) :
    (fieldBox B Q).IsCO := by
  refine R.box_co _ _ ?_ ?_
  · filter_upwards [ha, show ∀ᶠ q in cofinite, q ∉ Q from by simp [eventually_cofinite]]
      with q hq hn
    simp [focus,hn,hq]
  · intro q
    rw [focus]
    split
    · exact GLq.co_K0 ..
    · exact GLq.co_Kp ..

def zoom (B : Primes → ℕ) (p : Primes) (b : ℕ) (q : Primes) :=
  if q = p then max (B q) b else B q

theorem zoom_ae (ha : ∀ᶠ q in cofinite, B q = 0) (p b) :
    ∀ᶠ q in cofinite, zoom B p b q = 0 :=
  (ha.and (eventually_cofinite_ne p)).mono (fun _ h => by rw [zoom, ite_eq_right h.2,h.1])

theorem box_deep (hp : p ∉ Q) (b) :
    fieldBox (zoom B p b) Q ≤ Kp (p.val ^ b) := by
  apply (R.box_le ..).mpr
  intro q
  rw [focus,zoom,p.prop.factorization_pow]
  by_cases he : q = p
  · subst q
    rw [ite_eq_right hp,ite_eq_left rfl,Finsupp.single_eq_same]
    exact GLq.Kp_anti _ (le_max_right ..)
  rw [Finsupp.single_eq_of_ne (fun e => he (Subtype.ext e)),GLq.Kp_zero]
  split
  · exact GLq.K0_le ..
  · exact GLq.Kp_le ..

theorem box_room {R : Type} [CommRing R] {t : Test R GLAd}
    (h : Room B Q t) (p b) :
    fieldBox (zoom B p b) Q ≤ t.ker := by
  intro g hg
  have hg' : ∀ q, g q ∈ focus (zoom B p b) Q q := (Modularity.R.mem_box ..).mp hg
  refine h g ?_ ?_
  · intro q hq
    specialize hg' q
    rw [focus,ite_eq_right hq,zoom] at hg'
    split at hg'
    · exact GLq.Kp_anti _ (le_max_left ..) hg'
    · exact hg'
  · intro q hq
    simpa [focus,hq] using hg' q

variable [Packets]

/-- Candidate set containing all old weight-two rows. -/
def oldPool (ρ : Res p) (B : Primes → ℕ) : Set (Rows ρ) :=
  {j | weight j = (0,0) ∧ ∀ q, (j.val.loc q).Fixed (GLq.Kp q (B q)) ≠ ⊥}

theorem pool_finite [MixedTate.Modular.Weight.Theory] (ha : ∀ᶠ q in cofinite, B q = 0) :
    (oldPool ρ B).Finite := by
  obtain ⟨N,hN,h⟩ := Packets.bound (eventually_cofinite.mp ha).toFinset B
  apply ((Entry.finite_level_dvd {(0,0)} hN).preimage Subtype.val_injective.injOn).subset
  rintro j ⟨hw,hf⟩
  refine ⟨Finset.mem_singleton.mpr hw,h _ (fun q _ => hf q) (fun q hq => ?_)⟩
  simp at hq
  specialize hf q
  rwa [hq,GLq.Kp_zero,← Entry.good_iff] at hf

theorem box_local (e : Entry) (he : e.gl.Fixed (fieldBox B Q) ≠ ⊥) (q) :
    (e.loc q).Fixed (focus B Q q) ≠ ⊥ := by
  have := e.gl_ai.nontrivial
  rw [← Submodule.nontrivial_iff_ne_bot,
      ← (e.hasFactor q).nontrivial_fixed_iff,Submodule.nontrivial_iff_ne_bot]
  exact ne_bot_of_le_ne_bot he (fixed_le_fixedAt _ (fun _ hg => (R.single_mem_box ..).mpr hg))

variable [GLq.Theory] [Weighted]

theorem old_cover (hρ : ρ.Good) (hp : p ∉ Q)
    (hr : Attaches r) (j) (hj : j ∈ flock ρ {(0,0)} (fieldBox B Q))
    (hg : ∀ q ∈ Q, (r j).gap q ≠ 0) :
    j ∈ oldPool ρ B := by
  refine ⟨hj.1,fun q => ?_⟩
  have h := box_local _ hj.2 q
  by_cases hq : q ∈ Q
  · rw [focus,ite_eq_left hq] at h
    have good : j.val.Good q :=
      by_contra fun hb => hg q hq
        ((hr j).gap_zero hρ (fun e => hp (e ▸ hq)) ((Probe.iw_hits _).mpr h) hb)
    exact ne_bot_of_le_ne_bot ((j.val.good_iff q).mp good)
      (Rep.Fixed_anti _ (GLq.Kp_le ..))
  rwa [focus,ite_eq_right hq] at h

theorem tuned {R : Type} [CommRing R] {t : Test R GLAd} {s : Signs}
    (hρ : ρ.Good) (ht : Signed p t s) :
    Tuned ρ s := by
  intro e he q hq
  obtain ⟨hc,h⟩ := pick_spec hρ (signed_ne ht hq).symm he (ht.sign q hq)
  refine ⟨hc, fun v => (e.hasFactor q).ext (fun f => ?_)⟩
  rw [map_smul, ← h]
  exact f.map_ρ _ _

variable [FrobeniusDensity] [MixedTate.Modular.Weight.Theory]

theorem uniform_rate (F : CoeffField p) [FiniteDimensional ℚ_[p] F]
    (hρ : ρ.Good) (ha : ∀ᶠ q in cofinite, B q = 0) (b) :
    ∃ n, ∀ Q, p ∉ Q → Rate F ρ Q b n (fieldBox (zoom B p b) Q) := by
  have : Finite (oldPool ρ (zoom B p b)) := (pool_finite (zoom_ae ha p b)).to_subtype
  let f : oldPool ρ (zoom B p b) → Rows ρ := Subtype.val
  obtain ⟨n,hn⟩ := uniform_works F f b
  exact ⟨n,fun _ hp => rate_of_works f hn (fun _ hr j hj hg =>
    ⟨⟨j,old_cover hρ hp hr j hj hg⟩,rfl⟩)⟩

theorem assemblyStepStats [SymbolLifting] [EichlerInjection] : GlobalStats where
  counts hρ _ _ _ ht hu := Pulse.counts ht hu hρ (tuned hρ ht)
  traces hρ F _ B ha := by
    choose L hL using uniform_rate F hρ ha
    refine ⟨L, ?_⟩
    intro u J _ Q hp t hr s ht
    apply traces_of_rate ht hρ (tuned hρ ht)
    intro b
    exact ⟨_,box_co (zoom_ae ha _ _) Q,
      (box_room hr _ _).trans (Test.ker_le_map_ker _ (algebraMap _ _)),
      box_deep hp b,hL b Q hp⟩

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse
