module

public import OAI.NumberTheory.Transcendence.Arith.Local.CycBridge
public import OAI.NumberTheory.Transcendence.Arith.Local.Split
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Complete splitting -/

section Split

variable (K : Type*) [Field K] [NumberField K]

variable (p) in
theorem splitsCompletely_iff_degree :
    SplitsCompletely K p ↔ ∀ v : PPlace K p, v.val.deg = 1 := by
  have hp := (Fact.out : p.Prime)
  simp only [FinPlace.deg, mul_eq_one]
  constructor
  · intro h v
    exact h.2 _ (by infer_instance) ((v.val.prime_mem_iff _ hp).mpr v.prop)
  · intro h
    refine ⟨hp, fun P hP hpP => ?_⟩
    have hne : P ≠ ⊥ := by
      rintro rfl; simp [hp.ne_zero] at hpP
    let w : FinPlace K := ⟨P, hP, hne⟩
    exact h ⟨w, (w.prime_mem_iff _ hp).mp hpP⟩

variable {K}

theorem degree_one_iff (σ : K →+* Qpbar p) :
    (PPlace.ofEmb σ).val.deg = 1 ↔
      ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  rw [← PPlace.card_fiber _ (Qpbar p), Nat.card_eq_one_iff_unique]
  simp only [IntermediateField.mem_bot, InfiniteGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro ⟨⟨h⟩, -⟩ x g
    have he := (PPlace.ofHom_eq_iff_exists_aut σ (g.toRingHom.comp σ)).mpr ⟨g, fun _ => rfl⟩
    exact DFunLike.congr_fun (congrArg Subtype.val (h ⟨_, he.symm⟩ ⟨σ, rfl⟩)) x
  · intro h
    have he (τ : K →+* Qpbar p) (e : PPlace.ofEmb τ = PPlace.ofEmb σ) : σ = τ := by
      obtain ⟨g, hg⟩ := (PPlace.ofHom_eq_iff_exists_aut σ τ).mp e.symm
      exact RingHom.ext fun x => (h x g).symm.trans (hg x)
    exact ⟨⟨fun a b => Subtype.ext ((he _ a.prop).symm.trans (he _ b.prop))⟩, ⟨σ, rfl⟩⟩

omit [NumberField K] in
theorem factor_qp (σ : K →+* Qpbar p)
    (h : ∀ x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p))) :
    ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ := by
  let e := botEquiv ℚ_[p] (Qpbar p)
  let f := σ.codRestrict _ h
  refine ⟨e.toRingHom.comp f, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply (f x))

theorem splitsCompletely_iff_mem_bot :
    SplitsCompletely K p ↔
      ∀ (σ : K →+* Qpbar p) x, σ x ∈ (⊥ : IntermediateField ℚ_[p] (Qpbar p)) := by
  simp_rw [splitsCompletely_iff_degree, ← degree_one_iff]
  exact ⟨fun h _ => h _, fun h v => by simpa using h v.embedding⟩

theorem SplitsCompletely.factor (hs : SplitsCompletely K p)
    (σ : K →+* Qpbar p) : ∃ j, (algebraMap ℚ_[p] (Qpbar p)).comp j = σ :=
  factor_qp σ (splitsCompletely_iff_mem_bot.mp hs σ)

theorem SplitsCompletely.exists_emb (hs : SplitsCompletely K p) :
    Nonempty (K →+* ℚ_[p]) := by
  obtain ⟨j, _⟩ := hs.factor (Classical.arbitrary _)
  exact ⟨j⟩

theorem splitsCompletely_of_emb [Normal ℚ K] (j : K →+* ℚ_[p]) :
    SplitsCompletely K p := by
  let := ((algebraMap ℚ_[p] (Qpbar p)).comp j).toAlgebra
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => IntermediateField.mem_bot.mpr ?_
  exact ⟨j _, σ.toRatAlgHom.restrictNormal_commutes K x⟩

theorem SplitsCompletely.of_hom {L : Type*} [Field L] [NumberField L]
    (hs : SplitsCompletely L p) (f : K →+* L) : SplitsCompletely K p := by
  refine splitsCompletely_iff_mem_bot.mpr fun σ x => ?_
  let := f.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let τ : L →ₐ[K] Qpbar p := IsAlgClosed.lift
  exact (τ.commutes x) ▸ splitsCompletely_iff_mem_bot.mp hs τ.toRingHom (f x)

end Split

section Split

variable (K : IntermediateField ℚ ℂ) [NumberField K]

variable (p) in
theorem splitsCompletely_iff_localField :
    SplitsCompletely K p ↔ ∀ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [splitsCompletely_iff_degree, (pPlace_surjective K p).forall, localField_eq_bot_iff,
    val_pPlace]

variable (p) in
theorem exists_emb_iff :
    Nonempty (K →+* ℚ_[p]) ↔ ∃ ι : qbar →+* Qpbar p, localField K ι = ⊥ := by
  simp_rw [eq_bot_iff, localField_le_emb]
  constructor
  · rintro ⟨j⟩
    obtain ⟨ι, hi⟩ := emb_surjective p K ((algebraMap ℚ_[p] (Qpbar p)).comp j)
    exact ⟨ι, fun x => by rw [hi]; exact IntermediateField.mem_bot.mpr ⟨j x, rfl⟩⟩
  · rintro ⟨ι, h⟩
    obtain ⟨j, _⟩ := factor_qp _ h
    exact ⟨j⟩

variable {K}

theorem SplitsCompletely.localField_eq_bot (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localField K ι = ⊥ :=
  (splitsCompletely_iff_localField ..).mp hs ι

theorem SplitsCompletely.localGal_eq_top (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p) :
    localGal K ι = ⊤ :=
  (Local.localField_eq_bot ..).mp (hs.localField_eq_bot ι)

theorem SplitsCompletely.resQ_mem (hs : SplitsCompletely K p) (ι : qbar →+* Qpbar p)
    (g : GQp p) : resQ ι g ∈ GK K := by
  rw [← mem_localGal, hs.localGal_eq_top]; trivial

theorem SplitsCompletely.sup {L : IntermediateField ℚ ℂ} [NumberField L]
    (hs : SplitsCompletely K p) (hs' : SplitsCompletely L p) :
    SplitsCompletely (K ⊔ L : IntermediateField ℚ ℂ) p :=
  (splitsCompletely_iff_localField ..).mpr fun ι => by
    rw [localField_sup, hs.localField_eq_bot, hs'.localField_eq_bot, sup_bot_eq]

end Split

/-! ### Global cyclotomic characters -/

@[fun_prop]
theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous

theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

theorem modCyc_surjective (n : ℕ) [NeZero n] : Function.Surjective (modCyc n) := by
  intro u
  have hn := NeZero.pos n
  have hz := isPrimitiveRoot_tateRoot n
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have h : IsConjRoot ℚ (tateRoot n ^ u.val.val) (tateRoot n) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hz' hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz hn)
  obtain ⟨σ, hσ⟩ := h.exists_algEquiv
  exact ⟨σ, (modCyc_eq_iff hz ..).mpr hσ⟩

theorem cycHat_surjective : Function.Surjective cycHat := by
  intro u
  let s (m : ℕ+) := {σ | ZHat.mod m (cycHat σ) = ZHat.mod m u}
  have hc (m : ℕ+) : IsClosed (s m) :=
    isClosed_eq ((ZHat.continuous_mod _).comp (Units.continuous_val.comp continuous_cycHat)) continuous_const
  have hne (m : ℕ+) : (s m).Nonempty := by
    obtain ⟨σ, hσ⟩ := modCyc_surjective m (Units.map (ZHat.mod m).toMonoidHom u)
    exact ⟨σ, (mod_cycHat ..).trans (congrArg Units.val hσ)⟩
  obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne (fun _ _ h _ => ZHat.mod_eq_of_dvd h)
  exact ⟨σ, Units.ext (ZHat.eq_of_mod fun m _ => hσ ⟨m, NeZero.pos m⟩)⟩

private theorem cyclo_isOpen {G H : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]
    {f : G →* H} (hc : Continuous f) (hs : Function.Surjective f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)).isOpenMap

theorem isOpenMap_cycHat : IsOpenMap cycHat :=
  cyclo_isOpen continuous_cycHat cycHat_surjective

/-! ### Inertia surjectivity at p -/

theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩

variable (ι : qbar →+* Qpbar p)

theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]

theorem modCyc_inertia_prime_surjective (u : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, modCyc p (resQ ι g) = u := by
  have h := modCyc_inertia_surjective ι 1
  rw [pow_one] at h
  exact h u

instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact

variable (p)

theorem cyc_inertia_surjective (u : ℤ_[p]ˣ) :
    ∃ g ∈ inertia p, cyc p g = u := by
  let i : qbar →+* Qpbar p := Classical.arbitrary _
  let s (n : ℕ) :=
    {g : inertia p | (modCyc (p ^ n) (resQ i g)).val = PadicInt.toZModPow n u.val}
  have hc (n : ℕ) : IsClosed (s n) :=
    isClosed_eq (Units.continuous_val.comp
      ((continuous_modCyc _).comp ((continuous_resQ i).comp continuous_subtype_val))) continuous_const
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro g hg
    simp only [s, Set.mem_ofPred] at hg ⊢
    rw [← cast_modCyc (pow_dvd_pow p (Nat.le_succ n)), hg,
      PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨g, hg, he⟩ := modCyc_inertia_surjective i n
      (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    exact ⟨⟨g, hg⟩, congrArg Units.val he⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  refine ⟨g, g.prop, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  rw [← cycQ_resQ i, cycQ_toZModPow]
  exact Set.mem_iInter.mp hg n

theorem cyc_surjective : Function.Surjective (cyc p) := by
  intro u
  obtain ⟨g, _, h⟩ := cyc_inertia_surjective p u
  exact ⟨g, h⟩

theorem cycQ_surjective : Function.Surjective (cycQ p) := by
  intro u
  obtain ⟨g, rfl⟩ := cyc_surjective p u
  exact ⟨_, cycQ_resQ (Classical.arbitrary _) g⟩

theorem isOpenMap_cyc : IsOpenMap (cyc p) :=
  cyclo_isOpen (continuous_cyc p) (cyc_surjective p)

theorem isOpenMap_cycQ : IsOpenMap (cycQ p) :=
  cyclo_isOpen (continuous_cycQ p) (cycQ_surjective p)

theorem isOpenMap_cyc_inertia : IsOpenMap (fun g : inertia p => cyc p g) := by
  refine cyclo_isOpen (f := (cyc p).comp (inertia p).subtype)
    ((continuous_cyc p).comp continuous_subtype_val) fun u => ?_
  obtain ⟨g, hg, he⟩ := cyc_inertia_surjective p u
  exact ⟨⟨g, hg⟩, he⟩

variable {p}

/-! ### Evaluation away from p -/

namespace IsGeoFrob

variable {q : ℕ} {g : GQp p} {n : ℕ}

theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])

theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem cycQ_inv (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι (g⁻¹))).val = q := by
  have hp := (Fact.out : p.Prime)
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, map_natCast]
  exact hg.modCyc_inv ι (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp
    (hp.dvd_of_dvd_pow h)))

theorem cycQ_mul (hg : IsGeoFrob g q) (hne : p ≠ ℓ) :
    (cycQ ℓ (resQ ι g)).val * q = 1 := by
  rw [← hg.cycQ_inv ι hne, map_inv, map_inv]
  exact Units.mul_inv _

end IsGeoFrob

theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)

theorem cycQ_inertia {g : GQp p} (hg : g ∈ inertia p)
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : p ≠ ℓ) : cycQ ℓ (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).cycQ_mul ι hne)

variable {ι} {K : IntermediateField ℚ ℂ}

namespace IsGeoFrobK

variable {σ : GK K} {n : ℕ}

theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn

theorem modCyc_mul (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n σ).val * resCard K ι = 1 := by
  rw [← h.modCyc_inv hn, map_inv]
  exact Units.mul_inv _

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem cycQ_inv (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.cycQ_inv ι hne

theorem cycQ_mul (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    (cycQ ℓ σ).val * resCard K ι = 1 := by
  rw [← h.cycQ_inv hne, map_inv]
  exact Units.mul_inv _

theorem cycQ_coe (h : IsGeoFrobK K ι σ) (hne : p ≠ ℓ) :
    ((cycQ ℓ σ).val : ℚ_[ℓ]) = (resCard K ι : ℚ_[ℓ])⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa using congrArg (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) (h.cycQ_mul hne)

end IsGeoFrobK

/-! ### Kernels -/

theorem ker_cycHat_le_modCyc (n : ℕ) : cycHat.ker ≤ (modCyc n).ker := by
  intro σ h
  rw [MonoidHom.mem_ker] at h ⊢
  obtain rfl | hn := eq_or_ne n 0
  · simp [modCyc]
  have : NeZero n := ⟨hn⟩
  exact Units.ext (by rw [← mod_cycHat, h, Units.val_one, map_one, Units.val_one])

theorem ker_modCyc_le {m n : ℕ} [NeZero n] (h : m ∣ n) :
    (modCyc n).ker ≤ (modCyc m).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  exact Units.ext (by rw [← cast_modCyc h, hσ, Units.val_one, ZMod.cast_one h, Units.val_one])

theorem ker_cycHat_le_cycQ (p : ℕ) [Fact p.Prime] :
    cycHat.ker ≤ (cycQ p).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  let P : Nat.Primes := ⟨p, Fact.out⟩
  change cycQ P σ = 1
  exact Units.ext (by rw [← proj_cycHat, hσ, Units.val_one, map_one, Units.val_one])

theorem ker_cycHat_le_iff {H : Subgroup GQ} (hH : IsOpen (H : Set GQ)) :
    cycHat.ker ≤ H ↔ ∃ n : ℕ, n ≠ 0 ∧ (modCyc n).ker ≤ H := by
  constructor
  · intro h
    by_contra! h'
    let s (n : ℕ+) := {σ | modCyc n σ = 1 ∧ σ ∉ H}
    have hc (n : ℕ+) : IsClosed (s n) :=
      (isClosed_eq (continuous_modCyc _) continuous_const).inter hH.isClosed_compl
    have hne (n : ℕ+) : (s n).Nonempty := by
      obtain ⟨σ, hσ, hn⟩ := Set.not_subset.mp (h' n (NeZero.ne _))
      exact ⟨σ, hσ, hn⟩
    obtain ⟨σ, hσ⟩ := ZHat.exists_all_pnat s hc hne
      (fun _ _ d _ he => ⟨ker_modCyc_le d he.1, he.2⟩)
    refine (hσ 1).2 (h (MonoidHom.mem_ker.mpr (Units.ext
      (ZHat.eq_of_mod fun n _ => ?_))))
    have hm : modCyc n σ = 1 := (hσ ⟨n, NeZero.pos n⟩).1
    rw [mod_cycHat, hm, Units.val_one, Units.val_one, map_one]
  · rintro ⟨n, _, hn⟩
    exact (ker_cycHat_le_modCyc n).trans hn

/-- The 2-primary Kronecker–Weber theorem for finite abelian
quotients, in kernel form. Assembly node. -/
class KWTwo : Prop where
  kernel (H : Subgroup GQ) (op : IsOpen (H : Set GQ))
    (comm : ∀ x y, x * y * x⁻¹ * y⁻¹ ∈ H)
    (n : ℕ) (ex : ∀ x, x ^ (2 ^ n : ℕ) ∈ H) :
    ∃ m : ℕ, m ≠ 0 ∧ (modCyc m).ker ≤ H

end OAI.NumberTheory.Transcendence.Arith.Local
