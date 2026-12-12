module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Relative
-- Use private lemmas about HasMean
import all OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity

/-!
# Chebotarev via cyclic preimages

For finite G and g ∈ G, rational prime p, count pairs (v,x):
v of degree one over p and x ∈ G conjugating a Frobenius representative
into g. We bound this count (cofinitely) by a weight with natural
mean one. This already implies Chebotarev, since summing the bounds
over all g gives no room left over.

Use the fixed field L of the preimage of H = zpowers g:
lift each pair (v,x) to a place w of L over v with g as a
Frobenius; as at most |H| pairs map to a given w, we need only count
primes of L giving g in its cyclic extension. Here use characters
and `PIT`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]

lemma mem_ones (p : Nat.Primes) (v : FinPlace K) :
    v ∈ ones K p ↔ v.resPrime = p ∧ v.f = 1 := by
  erw [ones, Finset.mem_filter, mem_pPlaces, ← Subtype.ext_iff]
  rfl

namespace Abelian

variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))

def hits (g : G) (p : Nat.Primes) :=
  (ones K p).filter fun v => ∃ σ ∈ Frobs v, q σ = g

def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ

def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩

open scoped IsMulCommutative in
lemma orthog [IsMulCommutative G] [Finite G] [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∑ χ, eval χ g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · rw [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G qbar h
  have ne : eval χ g ≠ 1 :=
    fun he => hχ (Units.ext (Subtype.ext he))
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl

variable [Reciprocity]

def ψ (χ : G →* (↥qbar)ˣ) : Hecke K := (gal q ho χ).hecke

include sur in
lemma ψ_eq_one (χ : G →* (↥qbar)ˣ) :
    ψ q ho χ = 1 ↔ χ = 1 := by
  rw [ψ, ← GalChar.hecke_one, GalChar.injective_hecke.eq_iff]
  constructor
  · intro he
    refine MonoidHom.ext fun g => ?_
    obtain ⟨σ, rfl⟩ := sur g
    exact Units.ext (show gal q ho χ σ = 1 from he ▸ rfl)
  · rintro rfl; exact CFT.Char.ext fun _ => rfl

variable [Finite G] [IsMulCommutative G]

lemma local_sum [Fintype (G →* (↥qbar)ˣ)] (g : G) (v : FinPlace K)
    (hu : ∀ χ, (ψ q ho χ).Unramified v) (σ : GK K) (hσ : σ ∈ Frobs v) :
    ∑ χ, eval χ g * ((ψ q ho χ).euler v : ℂ) =
      if q σ = g then (Nat.card G : ℂ) else 0 := by
  obtain ⟨p, ι, rfl, hσ⟩ := hσ
  refine (Finset.sum_congr rfl (fun χ _ => show _ = eval χ (g * (q σ)⁻¹) by
    rw [ψ, (gal q ho χ).match_hecke.euler ι (hu χ)
      (g := σ⁻¹) (by rwa [inv_inv]), map_mul, ← map_inv q]
    rfl)).trans ?_
  rw [orthog, mul_inv_eq_one, eq_comm (a := g)]

lemma expansion [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∀ᶠ p in cofinite, ∑ χ, eval χ g * CharacterSums.weight (ψ q ho χ) p =
      (↑(Nat.card G) * ↑(hits q g p).card : ℂ) := by
  have hu := eventually_all.mpr (fun χ => (ψ q ho χ).eventually_unramified)
  filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
    with p hp
  simp_rw [CharacterSums.weight, Finset.mul_sum]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, hits, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : ∀ χ, (ψ q ho χ).Unramified v :=
    by_contra fun hn => hp ⟨v, hn, ((mem_ones ..).mp hv).1⟩
  split_ifs with h
  · obtain ⟨σ, hσ, he⟩ := h
    rw [local_sum q ho g v huv σ hσ, ite_eq_left he]
  · obtain ⟨σ, hσ⟩ := frobs_nonempty v
    rw [local_sum q ho g v huv σ hσ, ite_eq_right fun he => h ⟨σ, hσ, he⟩]

include sur ho

open scoped IsMulCommutative in
lemma hasMean [Thesis.LTheory.{0}] (g : G) :
    HasMean (fun p => (Nat.card G : ℝ) * (hits q g p).card) 1 := by
  have : Finite (G →* (↥qbar)ˣ) := (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
  let := Fintype.ofFinite (G →* (↥qbar)ˣ)
  apply Boundary.hasMean (C := (Nat.card G : ℝ) * Module.finrank ℚ K)
  · refine CharacterSums.weight_boundary (ψ q ho) (fun χ => eval χ g) ?_ _ ?_
    · simp [ψ_eq_one q sur ho, eval]
    · simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using expansion q ho g
  · intro; positivity
  · intro p
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_filter_le ..).trans ((Finset.card_filter_le ..).trans
      (card_pPlaces_le K p.val))

end Abelian

lemma fiber_agree (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (σ τ : GQ) (hu : inertia p.val ≤ localGal K (ι.comp σ.toRingHom))
    (hf : (finPlace K (ι.comp σ.toRingHom)).f = 1)
    (he : finPlace K (ι.comp σ.toRingHom) = finPlace K (ι.comp τ.toRingHom)) :
    σ⁻¹ * τ ∈ GK K := by
  have htop : localGal K (ι.comp σ.toRingHom) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg,
      (inertia_le_localGal_iff ..).mp hu, one_mul, hf]
  obtain ⟨g, hg⟩ := ((finPlace_eq_iff ..).mp he).exists_post_eq
  have hg' : g ∈ localGal K (ι.comp σ.toRingHom) := htop ▸ trivial
  rw [mem_GK]
  intro x hx
  have e := hg x hx
  rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at e
  change σ.symm (τ x) = x
  rw [← show σ x = τ x from ι.injective e, σ.symm_apply_apply]

section
variable [Fintype G] (q : GK K →* G) (fr : FinPlace K → GK K)

/-- Pairs (v,x) taking the chosen Frobenius to the prescribed element. -/
def pairs (g : G) (p : Nat.Primes) :=
  ((ones K p) ×ˢ Finset.univ).filter fun (v, x) => x⁻¹ * q (fr v) * x = g

lemma mem_pairs (g : G) (p : Nat.Primes) (v : FinPlace K) (x : G) :
    (v, x) ∈ pairs q fr g p ↔ v ∈ ones K p ∧ x⁻¹ * q (fr v) * x = g := by
  simp [pairs]

variable {q fr} (sur : Function.Surjective q)
    (hfr : ∀ v, fr v ∈ Frobs v)

include sur hfr

lemma pair_bound {g : G} (H : Subgroup G) (hg : g ∈ H)
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L)
    (he : GKrel K L = H.comap q)
    (q' : GK L →* H) (hq' : ∀ σ, (q' σ).val = q (Subgroup.inclusion (GK_antitone h) σ))
    (p : Nat.Primes) (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal L ι) :
    (pairs q fr g p).card ≤ Nat.card H * (Abelian.hits q' ⟨g, hg⟩ p).card := by
  have ex : ∀ v ∈ ones K p, ∃ ι : qbar →+* Qpbar p,
      finPlace K ι = v ∧ IsGeoFrobK K ι (fr v) := by
    intro v hv
    obtain ⟨r, ι, rfl, hι⟩ := hfr v
    have rp : r = p := (Subtype.ext (by simp) : (finPlace K ι).resPrime = r).symm.trans
      ((mem_ones ..).mp hv).1
    subst r
    exact ⟨ι, rfl, hι⟩
  choose! i hi hf using ex
  choose τ hτ using sur
  let j v x := (i v).comp (τ x).val.toRingHom
  have mem σ : (σ : GK K).val ∈ GK L ↔ q σ ∈ H := by
    rw [← mem_GKrel, he, Subgroup.mem_comap]
  have hj v (hv : v ∈ ones K p) x : finPlace K (j v x) = v := by
    exact ((finPlace_eq_iff ..).mpr (samePlace_pre (i v) (τ x)).symm).trans (hi v hv)
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => finPlace L (j a.1 a.2))
    ?_ _ ?_
  · rintro ⟨v, x⟩ hx
    obtain ⟨hv, hx⟩ := (mem_pairs ..).mp hx
    let σ := (τ x)⁻¹ * fr v * τ x
    have qs : q σ = g := by simpa [σ, hτ] using hx
    have sl : σ.val ∈ GK L := (mem _).mpr (by rwa [qs])
    have sf : IsGeoFrobK K (j v x) σ := by
      rw [isGeoFrobK_pre K _ (τ x)]
      simpa [σ, ← mul_assoc] using hf v hv
    have hd := sf.resDeg_eq h sl
    rw [resDeg_eq_f, resDeg_eq_f, hj v hv, ((mem_ones ..).mp hv).2] at hd
    exact Finset.mem_filter.mpr ⟨(mem_ones ..).mpr ⟨Subtype.ext (by simp), hd⟩, ⟨_, sl⟩,
      ⟨p, _, rfl, sf.baseChange h sl⟩,
      Subtype.ext ((hq' _).trans qs)⟩
  · intro w hw
    let t := {a ∈ pairs q fr g p | finPlace L (j a.1 a.2) = w}
    change t.card ≤ _
    rcases t.eq_empty_or_nonempty with he | ⟨⟨v, x⟩, hx⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hx0, hx⟩ := Finset.mem_filter.mp hx
    have hv := ((mem_pairs ..).mp hx0).1
    have hd : (finPlace L (j v x)).f = 1 :=
      hx ▸ ((mem_ones ..).mp (Finset.mem_filter.mp hw).1).2
    have rel {u y} (hy : (u, y) ∈ t) : v = u ∧ x⁻¹ * y ∈ H := by
      obtain ⟨hy0, hy⟩ := Finset.mem_filter.mp hy
      have e := hx.trans hy.symm
      have e' := ((finPlace_eq_iff ..).mp e).of_le h
      have : v = u := by
        simpa only [hj v hv, hj u ((mem_pairs ..).mp hy0).1] using (finPlace_eq_iff ..).mpr e'
      subst u
      have hm := fiber_agree p (i v) (τ x) (τ y) (hu _) hd e
      exact ⟨rfl, by simpa only [map_mul, map_inv, hτ] using (mem ((τ x)⁻¹ * τ y)).mp hm⟩
    rw [← Set.ncard_coe_finset t, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun a => ⟨x⁻¹ * a.val.2, (rel a.prop).2⟩)
      (fun a b hab => Subtype.ext (Prod.ext
        ((rel a.prop).1.symm.trans (rel b.prop).1)
        (mul_left_cancel (congrArg Subtype.val hab))))

variable [Reciprocity] [Thesis.LTheory.{0}]

lemma majorant (ho : IsOpen (q.ker : Set (GK K))) (g : G) :
    ∃ w, HasMean w 1 ∧ ∀ᶠ p in cofinite, ((pairs q fr g p).card : ℝ) ≤ w p := by
  let H := Subgroup.zpowers g
  obtain ⟨L, _, h, he⟩ := exists_GKrel_eq (H.comap q) (Subgroup.isOpen_mono
    (fun σ hσ => Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp hσ]; exact H.one_mem))
    ho)
  let i := Subgroup.inclusion (GK_antitone h)
  let q' : GK L →* H := (q.comp i).codRestrict _ (fun σ =>
    Subgroup.mem_comap.mp (he ▸ mem_GKrel.mpr σ.prop : i σ ∈ H.comap q))
  have sur' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := sur x
    have : σ.val ∈ GK L := mem_GKrel.mp (he.symm ▸ Subgroup.mem_comap.mpr hx)
    exact ⟨⟨σ, this⟩, Subtype.ext rfl⟩
  have ho' : IsOpen (q'.ker : Set (GK L)) := by
    rw [show (q'.ker : Set (GK L)) = i ⁻¹' (q.ker : Set (GK K)) from
      Set.ext fun σ => MonoidHom.mem_ker.trans Subtype.ext_iff]
    exact ho.preimage (continuous_subtype_val.subtype_mk _)
  refine ⟨_, Abelian.hasMean q' sur' ho' ⟨g, Subgroup.mem_zpowers _⟩, ?_⟩
  filter_upwards [eventually_inertia_le L] with p hp
  exact_mod_cast pair_bound sur hfr H (Subgroup.mem_zpowers g) h he q' (fun _ => rfl) p hp

end

/-! ## Squeezing -/

lemma log_nn (n : ℕ) : 0 ≤ Real.log n / n := by
  rcases n with _|n
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

lemma hasMean_zero : HasMean (fun _ => 0) 0 := by
  simp [HasMean]

lemma sub {f g : Nat.Primes → ℝ} {x y} (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun p => f p - g p) (x - y) :=
  (Tendsto.sub hf hg).congr fun n => by rw [Finset.sum_sub_distrib, mul_sub]

lemma squeeze {f g h : Nat.Primes → ℝ} {x} (hf : HasMean f x) (hh : HasMean h x)
    (l : ∀ p, f p ≤ g p) (r : ∀ p, g p ≤ h p) : HasMean g x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hh
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => l p) (log_nn n))
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => r p) (log_nn n))

lemma squeeze_of_sum {I : Type} [Fintype I] (f : I → Nat.Primes → ℝ) (a : I → ℝ)
    (hs : HasMean (fun p => ∑ i, f i p) (∑ i, a i))
    (hm : ∀ i, ∃ w, HasMean w (a i) ∧ ∀ᶠ p in cofinite, f i p ≤ w p)
    (i : I) : HasMean (f i) (a i) := by
  choose v hv hm using hm
  let w i p := max (v i p) (f i p)
  have hw i : HasMean (w i) (a i) :=
    (hv i).congr ((hm i).mono fun p hp => (max_eq_left hp).symm)
  have sum0 : HasMean (fun p => ∑ i, (w i p - f i p)) 0 := by
    simpa [Finset.sum_sub_distrib] using sub (HasMean.sum hw) hs
  have term_nn i p : 0 ≤ w i p - f i p := sub_nonneg.mpr (le_max_right ..)
  have term0 : HasMean (fun p => w i p - f i p) 0 :=
    squeeze hasMean_zero sum0 (term_nn i)
      (fun p => Finset.single_le_sum (fun j _ => term_nn j p) (Finset.mem_univ i))
  simpa using sub (hw i) term0

section

variable [Fintype G]
variable (q : GK K →* G) (sur : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K)))
  (fr : FinPlace K → GK K) (hfr : ∀ v, fr v ∈ Frobs v)

lemma sum_pairs {s : Finset G} (hs : ClassSet (s : Set G)) (p : Nat.Primes) :
    ∑ g ∈ s, ((pairs q fr g p).card : ℝ) =
      Fintype.card G * ((ones K p).filter fun v => q (fr v) ∈ s).card := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, mul_comm, ← Finset.card_univ, ← Finset.card_product]
  let F (a : FinPlace K × G) := a.2⁻¹ * q (fr a.1) * a.2
  congr 1
  refine (Finset.sum_card_fiberwise_eq_card_filter ((ones K p) ×ˢ Finset.univ) s F).trans ?_
  congr 1
  ext ⟨v, x⟩
  have : F (v,x) ∈ s ↔ q (fr v) ∈ s := by simpa [F] using hs.iff x⁻¹ (q (fr v))
  simp [this]

variable [Reciprocity] [Thesis.LTheory.{0}]
include sur ho hfr

lemma hasMean_pairs (g : G) : HasMean (fun p => ((pairs q fr g p).card : ℝ)) 1 := by
  refine squeeze_of_sum _ (fun _ => 1) ?_ (majorant sur hfr ho) g
  have hs : ClassSet ((Finset.univ : Finset G) : Set G) := by
    intro _ _ _; simp
  simp_rw [sum_pairs q fr hs]
  simpa using (hasMean_ones K).const_mul (Fintype.card G)

lemma hasMean_classSet {s : Finset G} (hs : ClassSet (s : Set G)) :
    HasMean (fun p => (((ones K p).filter fun v => q (fr v) ∈ s).card : ℝ))
      (s.card / (Fintype.card G : ℝ)) := by
  have h : HasMean (fun p => ∑ g ∈ s, ((pairs q fr g p).card : ℝ)) s.card := by
    simp_rw [← Finset.sum_attach s]
    simpa using HasMean.sum (fun g : s => hasMean_pairs q sur ho fr hfr g)
  simp_rw [sum_pairs q fr hs] at h
  simpa [div_eq_inv_mul, ← mul_assoc] using h.const_mul (Fintype.card G : ℝ)⁻¹

end

/-! ## Prime counting to density -/

open Topology

def count (S : Set (FinPlace K)) (n : ℕ) :=
  (((placeScale K).finite n).toFinset).filter fun v => v ∈ S

lemma mem_count {S : Set (FinPlace K)} {v : FinPlace K} {n} :
    v ∈ count S n ↔ Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S := by
  rw [count, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

lemma resPrime_le (v : FinPlace K) : v.resPrime.val ≤ v.asIdeal.absNorm := by
  rw [v.absNorm_eq]
  exact le_self_pow₀ v.resPrime.property.one_lt.le v.f_pos.ne'

lemma card_le (s : Finset (FinPlace K)) (t : Finset Nat.Primes)
    (h : ∀ v ∈ s, v.resPrime ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card :=
  Finset.card_le_mul_card_image_of_maps_to h _ fun p _ =>
    (Finset.card_le_card (fun _ hv =>
      mem_pPlaces.mpr (congrArg (fun a : Nat.Primes => a.val) (Finset.mem_filter.mp hv).2))).trans
      (card_pPlaces_le K p.val)

def high (S : Set (FinPlace K)) (n : ℕ) := (count S n).filter fun v => ¬ v.f = 1

lemma card_primes_le (n : ℕ) : (primes n).card ≤ n := by
  conv => rhs; rw [← Nat.card_Ioc 0 n |>.trans (Nat.sub_zero _)]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun p hp => Finset.mem_Ioc.mpr ⟨p.property.pos, mem_primes.mp hp⟩)
    Subtype.val_injective.injOn

lemma high_le (S : Set (FinPlace K)) (n : ℕ) :
    (high S n).card ≤ Module.finrank ℚ K * n.sqrt := by
  refine (card_le _ (primes n.sqrt) ?_).trans (Nat.mul_le_mul_left _ (card_primes_le _))
  intro v hv
  obtain ⟨hv, hf⟩ := Finset.mem_filter.mp hv
  rw [mem_primes, Nat.le_sqrt, ← sq]
  refine le_trans ?_ (mem_count.mp hv).1
  rw [v.absNorm_eq]
  exact pow_le_pow_right₀ v.resPrime.property.one_lt.le (by have := v.f_pos; omega)

def onesIn (S : Set (FinPlace K)) (p : Nat.Primes) :=
  (ones K p).filter fun v => v ∈ S

lemma count_eq (S : Set (FinPlace K)) (n : ℕ) :
    (count S n).card = ∑ p ∈ primes n, (onesIn S p).card + (high S n).card := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun v => v.f = 1)]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (t := primes n) (f := FinPlace.resPrime)]
  · refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext v
    simp only [onesIn, Finset.mem_filter, mem_count, mem_ones]
    exact ⟨fun ⟨⟨⟨_, hv⟩, hf⟩, he⟩ => ⟨⟨he, hf⟩, hv⟩,
      fun ⟨⟨he,hf⟩,hv⟩ => ⟨⟨⟨by simpa [v.absNorm_eq,hf,he] using mem_primes.mp hp,hv⟩,hf⟩,he⟩⟩
  · exact fun v hv => mem_primes.mpr
      ((resPrime_le v).trans (mem_count.mp (Finset.mem_filter.mp hv).1).1)

lemma tendsto_high (S : Set (FinPlace K)) :
    Tendsto (fun n : ℕ => Real.log n / n * (high S n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hm := h.const_mul (Module.finrank ℚ K : ℝ)
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun n => mul_nonneg (log_nn n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  calc
    _ ≤ Real.log n / n * (Module.finrank ℚ K * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast high_le S n)
        (mul_le_mul_of_nonneg_left hle (by positivity))) (log_nn n)
    _ = _ := by field_simp; rw [Real.sq_sqrt (by positivity)]; ring

lemma tendsto_count {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    Tendsto (fun n : ℕ => Real.log n / n * (count S n).card) atTop (𝓝 a) := by
  simpa only [count_eq, Nat.cast_add, Nat.cast_sum, mul_add, add_zero] using
    Tendsto.add h (tendsto_high S)

variable [Thesis.LTheory.{0}]

lemma density {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    PlaceDensity S a := by
  have hu : HasMean (fun p => ((onesIn (Set.univ : Set (FinPlace K)) p).card : ℝ)) 1 := by
    simpa [onesIn] using hasMean_ones K
  have ht := (tendsto_count h).div (tendsto_count hu) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log n / n ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (lt_trans zero_lt_one hn').ne'
  rw [Pi.div_apply, Scale.ratio, mul_div_mul_left _ _ hl]
  have e (T : Set (FinPlace K)) :
      (count T n : Set _) = {v | (placeScale K).height v ≤ n ∧ v ∈ T} :=
    Set.ext fun _ => mem_count
  simp_rw [← Set.ncard_coe_finset, e]
  simp

lemma prime_mean : HasMean (fun _ => 1) 1 := by
  simpa using Cyclic.total (1 : GQ →* Unit) (fun _ => ⟨1, rfl⟩) (.const _)

lemma prime_mean_ind {s : Set Nat.Primes} {a : ℝ} (hs : PrimeDensity s a) :
    HasMean (fun p => if p ∈ s then 1 else 0) a := by
  have h := Tendsto.mul prime_mean hs
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [primeScale.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have e : {p | primeScale.height p ≤ n} = primes n := Set.ext fun _ => mem_primes.symm
  rw [e, Set.ncard_coe_finset] at hn
  rw [Scale.ratio, e, show {p | primeScale.height p ≤ n ∧ p ∈ s} =
    (primes n).filter (· ∈ s) by ext; simp [mem_primes, primeScale],
    Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.sum_filter]
  simp [mul_assoc, mul_div_cancel₀ _ hn.ne']

variable (K) in
lemma density_pull {s : Set Nat.Primes} (hs : PrimeDensity s 0) :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ s} 0 := by
  have h := (prime_mean_ind hs).const_mul (Module.finrank ℚ K)
  rw [mul_zero] at h
  refine density (squeeze hasMean_zero h (fun _ => Nat.cast_nonneg _) fun p => ?_)
  split_ifs with hp
  · rw [mul_one, Nat.cast_le]
    exact (Finset.card_filter_le ..).trans
      ((Finset.card_filter_le ..).trans (card_pPlaces_le K p.val))
  · rw [mul_zero, Nat.cast_nonpos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv, (hv' : v.resPrime ∈ s)⟩ := Finset.mem_filter.mp hv
    exact hp (((mem_ones ..).mp hv).1 ▸ hv')

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Arith Chebotarev

public theorem Chebot.of_hypotheses [CFT.Reciprocity] [Thesis.LTheory.{0}] : Chebot where
  degree K _ := by
    refine density ?_
    have e p : onesIn {v : FinPlace K | v.f = 1} p = Prime.PIT.ones K p := by
      ext v
      simp [onesIn, mem_ones]
    simp_rw [e]
    exact Prime.PIT.hasMean_ones K
  tendsto_resPrime K _ := by
    intro s (hs : PrimeDensity s 1)
    change PlaceDensity (FinPlace.resPrime ⁻¹' s) 1
    have hc : PrimeDensity sᶜ 0 := by simpa using hs.compl
    simpa [Set.preimage, Set.compl_ofPred] using (density_pull K hc).compl
  exists_density {K} _ {G} _ _ q sur ho {s} hs := by
    classical
    let := Fintype.ofFinite G
    have sel (v) : ∃ σ ∈ Frobs v, (q σ ∈ s ↔ ∃ τ ∈ Frobs v, q τ ∈ s) := by
      by_cases h : ∃ τ ∈ Frobs v, q τ ∈ s
      · obtain ⟨τ, hτ, ht⟩ := h
        exact ⟨τ, hτ, (iff_of_true ht ⟨τ,hτ,ht⟩)⟩
      · obtain ⟨τ, hτ⟩ := frobs_nonempty v
        exact ⟨τ, hτ, iff_of_false (fun ht => h ⟨τ,hτ,ht⟩) h⟩
    choose fr hfr he using sel
    refine density ?_
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    simpa only [onesIn, Set.mem_ofPred_eq, Set.mem_toFinset, he] using
      hasMean_classSet q sur ho fr hfr (s := s.toFinset) (by simpa)

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
