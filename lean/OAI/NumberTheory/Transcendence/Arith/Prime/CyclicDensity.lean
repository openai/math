module

public import OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
# Natural Chebotarev for cyclic tests

Real weights on the subgroups, summed on generated cyclic subgroups.
Reduce to indicators of membership in a subgroup. Symmetrize the
Frobenius data under conjugation; then for subgroup indicators, counting
uses degree-one places. Apply the prime ideal theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Local Filter
open scoped Topology Classical

namespace HasMean

theorem const_mul {m : Nat.Primes → ℝ} {z} (h : HasMean m z) (r : ℝ) :
    HasMean (fun p => r * m p) (r * z) :=
  (Tendsto.const_mul r h).congr fun n => by rw [← Finset.mul_sum, mul_left_comm]

theorem sum {I : Type} [Fintype I] {m : I → Nat.Primes → ℝ} {z : I → ℝ}
    (h : ∀ i, HasMean (m i) (z i)) :
    HasMean (fun p => ∑ i, m i p) (∑ i, z i) :=
  (tendsto_finsetSum _ (fun i _ => h i)).congr fun n => by
    rw [← Finset.mul_sum, Finset.sum_comm]

theorem congr {m m' : Nat.Primes → ℝ} {z} (h : HasMean m z)
    (he : m =ᶠ[cofinite] m') : HasMean m' z := by
  have hf : {p | m p ≠ m' p}.Finite := he
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' := Tendsto.add h (hl.mul_const (∑ p ∈ hf.toFinset, (m' p - m p)))
  rw [zero_mul, add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (hf.toFinset.sup Subtype.val)] with n hn
  have hsub : hf.toFinset ⊆ primes n := fun _ hp =>
    mem_primes.mpr ((Finset.le_sup hp).trans hn)
  rw [Finset.sum_subset hsub, Finset.sum_sub_distrib]
  · ring
  · intro p _ hp
    simpa [sub_eq_zero, eq_comm] using hp

end HasMean

namespace Cyclic

/-- Decompose a function on a finite poset. -/
theorem expand {S : Type} [PartialOrder S] [Fintype S] (w : S → ℝ) :
    ∃ c : S → ℝ, ∀ s, ∑ t, (if s ≤ t then c t else 0) = w s := by
  let U (s : S) := Finset.univ.filter (s ≤ ·)
  let f : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c s => ∑ t ∈ U s, c t
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro c h
    ext s
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      have he : ∑ t ∈ U s, c t = 0 := congrFun h s
      rwa [Finset.sum_eq_single_of_mem s (by simp) (fun t ht hts =>
        ih t (lt_of_le_of_ne (Finset.mem_filter.mp ht).2 (Ne.symm hts)))] at he
  obtain ⟨c,hc⟩ := f.surjective_of_injective hi w
  exact ⟨c, fun s => by rw [← Finset.sum_filter]; exact congrFun hc s⟩

variable {G : Type} [Group G]

def emb (p : Nat.Primes) := Classical.ofNonempty (α := (qbar →+* Qpbar p))

def g (p : Nat.Primes) := (exists_geoFrob p.val).choose

def F (p : Nat.Primes) := resQ (emb p) (g p)

def twist (q : GQ →* G) (p : Nat.Primes) (x : G) := x⁻¹ * q (F p) * x

section

variable (K : IntermediateField ℚ ℂ) [NumberField K]

def embAt (p : Nat.Primes) (σ : GQ) := (emb p).comp σ.toRingHom

def v (p : Nat.Primes) (σ : GQ) := finPlace K (embAt p σ)

lemma mem (p : Nat.Primes) (σ : GQ) :
    v K p σ ∈ ones K p ↔ (v K p σ).f = 1 := by
  simp [ones, v]

lemma onto (p : Nat.Primes) (w : FinPlace K) (hw : w ∈ ones K p) :
    ∃ σ, v K p σ = w := by
  obtain ⟨ι,h⟩ := pPlace_surjective K p.val ⟨w,mem_pPlaces.mp (Finset.mem_filter.mp hw).1⟩
  obtain ⟨σ,rfl⟩ := exists_gq_comp (emb p) ι
  exact ⟨σ,congrArg Subtype.val h⟩

variable {K} {q : GQ →* G} {H : Subgroup G} (hK : GK K = H.comap q)
  {p : Nat.Primes} (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι)
include hK hu

lemma criterion (σ : GQ) :
    v K p σ ∈ ones K p ↔ twist q p (q σ) ∈ H := by
  have hg : IsGeoFrob (g p) p.val := (exists_geoFrob p.val).choose_spec
  have he := hg.pow_mem_iff (hu (embAt p σ)) 1
  rw [pow_one, Nat.dvd_one, resDeg_eq_f] at he
  rw [mem, v, ← he, mem_localGal, hK, Subgroup.mem_comap, embAt, resQ_pre,
    map_mul, map_mul, map_inv]
  rfl

lemma fiber (σ τ : GQ) (hs : v K p σ ∈ ones K p) :
    v K p σ = v K p τ ↔ (q σ)⁻¹ * q τ ∈ H := by
  have htop : localGal K (embAt p σ) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg]
    rw [(inertia_le_localGal_iff ..).mp (hu _), one_mul]
    exact (mem ..).mp hs
  rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, ← hK, mem_GK, v, v, finPlace_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h.exists_post_eq
    have hg' : g ∈ localGal K (embAt p σ) := htop ▸ trivial
    have he := hg x hx
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at he
    change σ.symm (τ x) = x
    rw [← show σ x = τ x from (emb p).injective he, σ.symm_apply_apply]
  · intro h x hx
    change ‖emb p (σ x)‖ = ‖emb p (τ x)‖
    rw [← σ.apply_symm_apply (τ x), show σ.symm (τ x) = x from h x hx]

lemma sym_membership [Fintype G] (sur : Function.Surjective q) (a : ℝ) :
    (∑ x, if twist q p x ∈ H then a else 0) =
      (∑ x : G, if x ∈ H then a else 0) * (ones K p).card := by
  choose f hf using sur
  have ht x :
      (if twist q p x ∈ H then a else 0) =
        ∑ w ∈ ones K p, if w = v K p (f x) then a else 0 := by
    have h := criterion hK hu (f x)
    rw [hf] at h
    simp [h]
  simp_rw [ht]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨σ,rfl⟩ := onto K p w hw
  simp_rw [fun x => fiber hK hu σ (f x) hw, hf]
  exact Equiv.sum_comp (Equiv.mulLeft (q σ)⁻¹) (fun x => if x ∈ H then a else 0)

end

variable [Fintype G] (q : GQ →* G)

def Good (f : G → ℝ) :=
  HasMean (fun p => ∑ x, f (twist q p x)) (∑ x, f x)

lemma good_sum {I : Type} [Fintype I] (f : I → G → ℝ) (h : ∀ i, Good q (f i)) :
    Good q (fun x => ∑ i, f i x) := by
  unfold Good
  rw [Finset.sum_comm]
  exact (HasMean.sum h).congr (Eventually.of_forall fun _ => Finset.sum_comm)

variable [Thesis.LTheory.{0}] (sur : Function.Surjective q) (lc : IsLocallyConstant q)
include sur lc

theorem good_subgroup (H : Subgroup G) (a : ℝ) :
    Good q (fun x => if x ∈ H then a else 0) := by
  obtain ⟨K,_,hK⟩ := exists_GK_eq (H.comap q) (lc H)
  have h := (hasMean_ones K).const_mul (∑ x : G, if x ∈ H then a else 0)
  rw [mul_one] at h
  refine h.congr ?_
  filter_upwards [eventually_inertia_le K] with p hu
  exact (sym_membership hK hu sur a).symm

theorem good_generated (w : Subgroup G → ℝ) :
    Good q (fun x => w (Subgroup.zpowers x)) := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨c,hc⟩ := expand w
  simp_rw [← hc, Subgroup.zpowers_le]
  exact good_sum _ _ (fun H => good_subgroup q sur lc H _)

theorem total :
    HasMean (fun _ => Fintype.card G) (Fintype.card G) := by
  simpa [Good] using good_generated q sur lc (fun _ => 1)

variable (Q : GQ → Prop)
  (hc : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
  (hw : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
include hc hw

theorem passing :
    HasMean (fun p => if Q (F p) then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) := by
  let W (H : Subgroup G) := ∃ σ, Q σ ∧ Subgroup.zpowers (q σ) = H
  let w (H) : ℝ := if W H then 1 else 0
  let f (x : G) := w (Subgroup.zpowers x)
  have resp (σ τ) (he : Subgroup.zpowers (q σ) = Subgroup.zpowers (q τ)) : Q σ ↔ Q τ := by
    obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.le)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.ge)
    exact hw σ τ m n hm.symm hn.symm
  have mf σ : f (q σ) = if Q σ then 1 else 0 := by
    have : W (Subgroup.zpowers (q σ)) ↔ Q σ :=
      ⟨by rintro ⟨_,h,e⟩; exact (resp _ _ e).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    simp [f, w, this]
  have mx x : f x = if x ∈ q '' {σ | Q σ} then 1 else 0 := by
    obtain ⟨σ,rfl⟩ := sur x
    have : q σ ∈ q '' {σ | Q σ} ↔ Q σ :=
      ⟨by rintro ⟨τ,h,e⟩; exact (resp τ σ (by rw [e])).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    rw [mf, this]
  have eq : ∑ x, f x = (q '' {σ | Q σ}).ncard := by
    simp_rw [mx]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
    congr 2
    ext
    simp
  have mt (p x) : f (twist q p x) = if Q (F p) then 1 else 0 := by
    obtain ⟨τ,rfl⟩ := sur x
    rw [show twist q p (q τ) = q (τ⁻¹ * F p * τ⁻¹⁻¹) by simp [twist],
      mf, hc]
  rw [← eq]
  refine HasMean.congr (good_generated q sur lc w) (Eventually.of_forall fun p => ?_)
  change ∑ x, f (twist q p x) = _
  simp_rw [mt]
  split <;> simp

theorem equidistribution (P : Nat.Primes → Prop)
    (hp : ∀ᶠ p : Nat.Primes in cofinite, P p ↔ Q (F p)) :
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / (Fintype.card G : ℝ))) := by
  have hp' : HasMean (fun p => if P p then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) :=
    (passing q sur lc Q hc hw).congr (hp.mono (by intro p he; simp only [he]))
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  refine (Tendsto.div hp' (total q sur lc) hn).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn'
  have hp : (1 : ℝ) < n := by exact_mod_cast hn'
  have hl : Real.log n / n ≠ 0 :=
    div_ne_zero (Real.log_pos hp).ne' (zero_lt_one.trans hp).ne'
  rw [show {p : Nat.Primes | p.val ≤ n} = primes n by ext; simp [mem_primes],
    show {p : Nat.Primes | p.val ≤ n ∧ P p} = (primes n).filter P by ext; simp [mem_primes],
    Set.ncard_coe_finset, Set.ncard_coe_finset, Pi.div_apply, mul_div_mul_left _ _ hl,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hn]

end Cyclic

public theorem CyclicChebotarev.of_hypotheses : Thesis.LTheory.{0} → CyclicChebotarev := by
  intro _ G _ _ q lc Q hc hw P hp
  let := Fintype.ofFinite q.range
  have den : (Set.range q).ncard = Fintype.card q.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have num : (q '' {σ | Q σ}).ncard = (q.rangeRestrict '' {σ | Q σ}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ q.range)),
      Set.image_image]
    rfl
  rw [num, den]
  refine Cyclic.equidistribution q.rangeRestrict q.rangeRestrict_surjective ?_ Q hc ?_ P ?_
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, ho, hσ, hf⟩ := (IsLocallyConstant.iff_exists_open _).mp lc σ
    exact ⟨U, ho, hσ, fun τ ht => Subtype.ext (hf τ ht)⟩
  · intro σ τ m n hm hn
    exact hw σ τ m n (congrArg Subtype.val hm) (congrArg Subtype.val hn)
  · exact hp.mono fun p h =>
      h (Cyclic.emb p) (Cyclic.g p) (exists_geoFrob p.val).choose_spec

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
