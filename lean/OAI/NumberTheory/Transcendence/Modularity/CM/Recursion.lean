module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Rows
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Comparing the Euler recursion to Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter

namespace FormChar

variable {K : IntermediateField ℚ ℂ} [NumberField K] (θ : FormChar K) (k : Imag K)
  {p : Nat.Primes} (C : GK K →* (OBar p)ˣ)

def embed' (q : Nat.Primes) := (embed q).comp conjQ.toRingHom


include k in
lemma place_other (q : Nat.Primes) (g : GQ) (hg : g ∉ GK K) :
    finPlace K (embed' q) = finPlace K ((embed q).comp g.toRingHom) := by
  rw [finPlace_eq_iff]
  have e : (embed' q).comp (conjQ * g).toRingHom = (embed q).comp g.toRingHom := by
    ext x
    change embed q ((conjQ * conjQ) (g x)) = embed q (g x)
    rw [conjQ_mul_self]
    rfl
  rw [← e]
  exact samePlace_pre _ ⟨_,k.left.mpr hg⟩

include k in
lemma cover (q : Nat.Primes) (v : FinPlace K) (hv : v.resPrime = q) :
    v = finPlace K (embed q) ∨ v = finPlace K (embed' q) := by
  obtain ⟨ι,hι⟩ := pPlace_surjective K q ⟨v,congrArg Subtype.val hv⟩
  have ev : finPlace K ι = v := congrArg Subtype.val hι
  rw [← ev]
  obtain ⟨g,rfl⟩ := exists_gq_comp (embed q) ι
  by_cases hg : g ∈ GK K
  · exact .inl ((finPlace_eq_iff ..).mpr (samePlace_pre _ ⟨g,hg⟩)).symm
  · exact .inr (place_other k q g hg).symm

include k in
lemma inert_place (q) (h : FrobQ q ∉ GK K) :
    finPlace K (embed' q) = finPlace K (embed q) := by
  rw [place_other k _ _ h,FrobQ,loc,comp_resQ, finPlace_eq_iff]
  exact (samePlace_post K (embed q) (Frob q)).symm

include k in
lemma split_place (q) (h : FrobQ q ∈ GK K) (hu : inertia q.val ≤ localGal K (embed q)) :
    finPlace K (embed q) ≠ finPlace K (embed' q) := by
  have gen : localGal ⊥ (embed q) ≤ localGal K (embed q) :=
    ((isGeoFrobAt_bot (ι := embed q)).mpr (isGeoFrob_Frob q)).localGal_le
      _ (isClosed_localGal ..) (inf_le_left.trans hu) ((localGal K _).inv_mem h)
  rw [localGal_bot] at gen
  intro eq
  obtain ⟨g,σ,e⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp eq)
  have bad : conjQ = loc q g * σ.val := by
    apply AlgEquiv.ext
    intro x
    apply (embed q).injective
    rw [loc, AlgEquiv.mul_apply, resQ_apply]
    exact (DFunLike.congr_fun e x).symm
  exact k.nonreal (bad.symm ▸ (GK K).mul_mem (gen (Subgroup.mem_top g)) σ.prop)

variable (hlink : θ.Linked C)
include hlink

def via (p : Nat.Primes) : OBar p →+* ℂ :=
  (ιp p).toRingHom.comp (integers _).subtype

lemma step_link {q : Nat.Primes} (hne : q ≠ p) (ι : qbar →+* Qpbar q)
    (hu : inertia q ≤ localGal K ι)
    (hr : θ.Unram (finPlace K ι))
    (d : ℕ) (hd : ∀ n : ℕ, resQ ι (Frob q) ^ n ∈ GK K ↔ d ∣ n)
    (g : GK K) (he : g.val = resQ ι (Frob q) ^ d) :
    θ.N (θ.step (finPlace K ι)) = (q.val : ℚ)^d ∧
    (θ.weight (θ.step (finPlace K ι))).val = via p (C g).val := by
  have e (n) : resDeg K ι ∣ n ↔ d ∣ n := by
    rw [← (isGeoFrob_Frob q).pow_mem_iff hu, inv_pow, Subgroup.inv_mem_iff,
      mem_localGal, map_pow, hd]
  have heq : resDeg K ι = d :=
    Nat.dvd_antisymm ((e d).mpr dvd_rfl) ((e _).mp dvd_rfl)
  have hg : IsGeoFrobK K ι g⁻¹ := by
    refine ⟨(Frob q)⁻¹ ^ d, ⟨((isGeoFrob_Frob q).pow_mem_iff hu d).mpr (by rw [heq]),
      ?_⟩, ?_⟩
    · rw [resCard_eq_pow,heq]
      exact (isGeoFrob_Frob q).pow d
    · rw [inv_pow,map_inv,map_pow,Subgroup.coe_inv,he]
  exact ⟨by rw [N_step, resPrime_finPlace, ← resDeg_eq_f, heq],
    (hlink q hne ι hr g hg _ (FinPlace.ord_uniformizer _)).symm⟩

include k in
omit hlink [NumberField K] in
lemma pow_inert {g} (hg : g ∉ GK K) (n : ℕ) :
    g ^ n ∈ GK K ↔ 2 ∣ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Subgroup.mul_mem_iff_of_index_two k.index, ih]
    simp only [hg,iff_false]
    omega

lemma compat (hs : ∀ n, Summable (θ.term n)) (q : Nat.Primes) (hne : q ≠ p)
    (hu : ∀ ι : qbar →+* Qpbar q, inertia q ≤ localGal K ι)
    (hr : ∀ ι : qbar →+* Qpbar q, θ.Unram (finPlace K ι))
    (n : ℕ) :
    via p ((k.induced C).tr (FrobQ q)) * θ.a n =
      θ.a (q.val*n) + via p ((k.induced C).det (FrobQ q)).val *
        θ.a ((n : ℚ)/q.val) := by
  by_cases h : FrobQ q ∈ GK K
  · have he : resQ (embed' q) (Frob q) = conjQ * FrobQ q * conjQ := by
      rw [embed', resQ_pre, inv_eq_of_mul_eq_one_right conjQ_mul_self]; rfl
    have h' := k.both.mpr h
    have hd (g) (hg : g ∈ GK K) (i : ℕ) : g^i ∈ GK K ↔ 1 ∣ i :=
      iff_of_true ((GK K).pow_mem hg _) (one_dvd _)
    obtain ⟨nv,wv⟩ := θ.step_link C hlink hne (embed q) (hu _) (hr _)
      1 (hd _ h) ⟨_,h⟩ (pow_one _).symm
    obtain ⟨nw,ww⟩ := θ.step_link C hlink hne (embed' q) (hu _) (hr _)
      1 (hd _ (he.symm ▸ h')) ⟨_,h'⟩ (by rw [pow_one,he])
    rw [k.tr_induced_mem C h,k.det_induced_mem C h,map_add,Units.val_mul,map_mul, ← wv, ← ww]
    rw [pow_one] at nv nw
    exact θ.split_pair hs q _ _ (split_place k q h (hu _)) (hr _) (hr _) (cover k q) nv nw n
  · obtain ⟨nv,wv⟩ := θ.step_link C hlink hne (embed q) (hu _) (hr _)
      2 (pow_inert k h) ⟨_,Subgroup.sq_mem_of_index_two k.index (FrobQ q)⟩ rfl
    have hc := θ.inert hs q _ (hr (embed q))
      (fun u hu => (cover k q u hu).elim id (fun e => e.trans (inert_place k q h))) nv n
    rw [k.tr_induced_notMem C h, k.det_induced_notMem C h, map_zero, zero_mul,
      hc,wv,Units.val_neg,map_neg,neg_mul,add_neg_cancel]

def traceFn (q : Nat.Primes) :=
  via p ((k.induced C).tr (FrobQ q))

def neb (q : Nat.Primes) :=
  via p ((k.induced C).det (FrobQ q)).val / q.val

omit hlink [NumberField K] in
lemma neb_ne_zero (q) : neb k C q ≠ 0 :=
  div_ne_zero (((_ : (OBar p)ˣ).isUnit.map (via p)).ne_zero)
    (by exact_mod_cast q.2.ne_zero)

omit hlink [NumberField K] in
lemma mul_neb (q) :
    (q.val : ℂ) * neb k C q = via p ((k.induced C).det (FrobQ q)).val := by
  rw [neb,mul_comm,div_mul_cancel₀]
  exact_mod_cast q.2.ne_zero

lemma recurs (hs : ∀ n, Summable (θ.term n)) :
    Classicality.Recurs (fun n => θ.a n) (traceFn k C) (neb k C) := by
  have hf : ∀ᶠ q : Nat.Primes in cofinite,
      ∀ ι : qbar →+* Qpbar q, θ.Unram (finPlace K ι) := by
    refine ((eventually_cofinite.mp θ.almost_unram).image FinPlace.resPrime).subset ?_
    intro q hq
    obtain ⟨ι,hι⟩ := not_forall.mp hq
    exact ⟨finPlace K ι,hι,Subtype.ext (resPrime_finPlace ..)⟩
  filter_upwards [eventually_inertia_le K,hf,eventually_cofinite_ne p] with q hu hr hne n
  rw [traceFn,mul_neb, ← a_frac,Nat.cast_mul]
  exact θ.compat k C hlink hs q hne hu hr n

end FormChar
end OAI.NumberTheory.Transcendence.Modularity.CM
