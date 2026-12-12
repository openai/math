module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.HasseSpec
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Frame
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety
import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Patching by Kummer, and final assembly
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Filter Topology Local Place CFT.Kummer


variable {K L : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
variable (ι : qbar →+* Qpbar p)
variable {N m : ℕ}

open IntermediateField in
private lemma ready (hN : 0 < N) : ∃ L : IntermediateField ℚ ℂ,
    NumberField L ∧ K ≤ L ∧ Ready L N := by
  have h : 0 < N * 4 := by positivity
  let : NeZero (N * 4) := ⟨h.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (N * 4)
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := adjoin.finiteDimensional (hζ.isIntegral h).tower_top
  have he (x : ℂ) (hx : x ^ (N * 4) = 1) : x ∈ K ⊔ ℚ⟮ζ⟯ := by
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact (show ℚ⟮ζ⟯ ≤ K ⊔ ℚ⟮ζ⟯ from le_sup_right) (pow_mem (mem_adjoin_simple_self ℚ ζ) i)
  exact ⟨_, {}, le_sup_left,
    he _ (by rw [pow_mul', Complex.I_pow_four, one_pow]),
    fun x hx => he x (by rw [pow_mul, hx, one_pow])⟩

omit [NumberField K] in
private lemma Ready.root (h : Ready K N) [NeZero m] (hm : m ∣ N) :
    ∃ ζ : K, IsPrimitiveRoot ζ m := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ m
  exact ⟨⟨ζ, h.2 _ (by rcases hm with ⟨_, rfl⟩; rw [pow_mul, hζ.pow_eq_one, one_pow])⟩,
    IsPrimitiveRoot.of_map_of_injective hζ K.val.injective⟩

private lemma over_fin {s : Set Nat.Primes} (hs : s.Finite) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  hs.preimage' (f := FinPlace.resPrime) fun q _ => (FinPlace.finite_resPrime K q.val).subset
    fun _ h => congrArg Subtype.val h

variable (K) in
private def Quiet (N : ℕ) (ι : qbar →+* Qpbar p) (σ : GQ) : Prop :=
  ∀ g : GQp p, resQ ι g = σ → g ∈ localGal K ι →
    ∀ (a : Qpbar p) (t : (fin (finPlace K ι)).Completionˣ),
      a ^ N = localMap K ι t → g a = a

private lemma quiet [NeZero N] (rd : Ready K N) :
    ∀ᶠ σ in 𝓝 (1 : GQ), Quiet K N ι σ := by
  obtain ⟨ζ, hζ⟩ := rd.root (dvd_refl N)
  let v := finPlace K ι
  let M := (fin v).Completion
  let U := (powMonoidHom (α := Mˣ) N).range
  have : U.FiniteIndex := v.finiteIndex_pow_range (NeZero.ne N)
  choose t ht using QuotientGroup.mk'_surjective U
  choose b hb using fun q => IsAlgClosed.exists_pow_nat_eq (localMap K ι (t q)) (Nat.pos_of_neZero N)
  have h : ∀ᶠ g : GQp p in 𝓝 1, ∀ q, g (b q) = b q := eventually_all.mpr fun q =>
    eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) 1
  rw [(isClosedEmbedding_resQ ι).isInducing.nhds_eq_comap, map_one, eventually_comap] at h
  filter_upwards [h] with σ hs g hg hh a x ha
  let q := QuotientGroup.mk' U x
  obtain ⟨u, hu⟩ : x / t q ∈ U := QuotientGroup.eq_iff_div_mem.mp (ht q).symm
  let y := localMap K ι u * b q
  have fixe : g y = y := by rw [show y = _ * b q from rfl, map_mul, hs g hg, fix_localMap ι _ hh]
  have he : y ^ N = a ^ N := by
    unfold y
    rw [mul_pow, hb, ← map_pow, ← map_mul, ha]
    congr 1
    exact congrArg Units.val (eq_div_iff_mul_eq'.mp hu)
  have hz : a ^ N ≠ 0 := ha.symm ▸ (map_ne_zero _).mpr x.ne_zero
  have yn : y ≠ 0 := fun h0 => hz (by rw [← he, h0, zero_pow (NeZero.ne N)])
  have hp := (hζ.map_of_injective (algebraMap K M).injective).map_of_injective
    (localMap K ι).injective
  have hratio : g (a / y) = a / y := fixed_pow_one hp g.toRingHom (fix_localMap ι _ hh)
    (by rw [div_pow, he, div_self hz])
  rwa [map_div₀, fixe, div_left_inj' yn] at hratio

section

variable [NeZero m] {ζ : K} {s : Report K (rootsOfUnity m qbar)}

private lemma input (hζ : IsPrimitiveRoot ζ m) (hs : Patchable s) :
    ∃ (y : (fin (finPlace K ι)).Completionˣ) (a : Qpbar p),
      ( (∀ g, s ι g = 1) → y = 1 ) ∧
      a ^ m = localMap K ι y ∧ a ≠ 0 ∧
      ∀ g : localInertia K ι, g.val a / a = ι (s ι g).val := by
  by_cases h : ∀ g, s ι g = 1
  · exact ⟨1, 1, fun _ => rfl, by simp, one_ne_zero, by simp [h]⟩
  obtain ⟨t, ht, r⟩ := hs.local_ext ι
  let f := (Units.map ι.toMonoidHom).comp ((rootsOfUnity m qbar).subtype.comp t)
  have hf (g) : f g ^ m = 1 :=
    by change Units.map ι.toMonoidHom (t g).val ^ m = 1
       rw [← map_pow, show (t g).val ^ m = 1 from (t g).prop, map_one]
  obtain ⟨b, hb⟩ := ninety (localGal K ι).subtype continuous_subtype_val f (by
    intro g k
    rw [map_mul, mul_right_inj]
    have hp := (hζ.map_of_injective
      (algebraMap K (fin (finPlace K ι)).Completion).injective).map_of_injective (localMap K ι).injective
    exact Units.ext (fixed_pow_one hp g.val.toRingHom (fix_localMap ι _ g.prop)
      (congrArg Units.val (hf k))).symm)
    (ht.mono fun g e => by simp [f, e]) (fun g e => by rw [show g = 1 from Subtype.ext e, map_one])
  let a := b⁻¹
  have ha (g) : f g = spin g.val a / a := by
    unfold a
    rw [hb, map_inv, inv_div_inv]
    rfl
  have hm : a.val ^ m ∈ localField K ι := by
    rw [mem_localField]
    intro g hg
    have he := hf ⟨g, hg⟩
    rw [ha, div_pow, div_eq_one, ← map_pow] at he
    exact congrArg Units.val he
  obtain ⟨y, hy⟩ := (Local.completionEquiv K ι).surjective ⟨_, hm⟩
  have he : localMap K ι y = a.val ^ m := congrArg Subtype.val hy
  have yz : y ≠ 0 := fun e => pow_ne_zero m a.ne_zero (by rw [← he, e]; exact map_zero (localMap K ι))
  refine ⟨Units.mk0 y yz, a, fun e => (h e).elim, he.symm, a.ne_zero, fun g => ?_⟩
  rw [← r]
  have e := congrArg Units.val (ha ⟨g, g.prop.2⟩).symm
  rw [Units.val_div_eq_div_val] at e
  exact e

private def kum (hζ : IsPrimitiveRoot ζ m) (x : Kˣ) : GK K →* rootsOfUnity m qbar :=
  (symbol hζ x).toMonoidHom.toHomUnits.codRestrict _ fun g => by
    rw [mem_rootsOfUnity]
    apply Units.ext
    change symbol hζ x g ^ m = 1
    rw [← CFT.Char.pow_apply, symbol_pow, CFT.Char.one_apply]

private def Match (L : IntermediateField ℚ ℂ) (s : Report K (rootsOfUnity m qbar))
    (t : GK K →* rootsOfUnity m qbar) (ι : qbar →+* Qpbar p) : Prop :=
  ∀ g : localInertia K ι, (resQ ι g ∈ GK L) →
    t (resK K ι ⟨g, g.prop.2⟩) = s ι g

private lemma at_one (hζ : IsPrimitiveRoot ζ m) (hs : Patchable s) (hm : m ∣ N)
    {v : FinPlace K} (hv : finPlace K ι = v) (exception : Prop)
    (hq : exception → ∀ σ ∈ GK L, Quiet K N ι σ)
    (hp : ¬exception → ¬p ∣ N) :
    ∃ y : (fin v).Completionˣ,
      ((∀ g, s ι g = 1) → y = 1) ∧
      ∀ x : Kˣ, (¬exception → y / (fin v).algebraUnits x ∈ (fin v).subgroup) →
        Match L s (kum hζ x) ι := by
  subst v
  obtain ⟨y, a, hsmall, ha, az, h⟩ := input ι hζ hs
  refine ⟨y, hsmall, fun x hx g hg => Subtype.ext (Units.ext (ι.injective ?_))⟩
  let d := y / (fin (finPlace K ι)).algebraUnits x
  let b := ι (root m x)
  have bz := (map_ne_zero ι).mpr (root_ne (n := m) x)
  have he : (a/b)^m = localMap K ι d := by
    unfold b d
    rw [div_pow, ha, ← map_pow, root_pow, Units.val_div_eq_div_val,
      map_div₀, coe_algebraUnits, localMap_algebra]
  have hf : g.val (a/b) = a/b := by
    by_cases e : exception
    · obtain ⟨r, rfl⟩ := hm
      exact hq e _ hg _ rfl g.prop.2 _ (d^r) (by rw [pow_mul, he, Units.val_pow_eq_pow_val, map_pow])
    · exact inertia_fix_of_unit (fun h' => hp e (dvd_trans h' hm)) g.prop.1
        (by rw [he, norm_localMap]; exact (mem_subgroup_fin ..).mp (hx e))
        (by rw [he, fix_localMap ι _ g.prop.2])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g.val).mpr bz) bz] at hf
  change ι (symbol hζ x (resK K ι ⟨g, g.prop.2⟩)) = ι (s ι g).val
  rw [symbol_apply, coe_resK, map_div₀, resQ_apply, ← h, div_eq_div_iff bz az, mul_comm]
  exact hf.symm

omit [NeZero m] in
private lemma move [(GK L).Normal] (hs : Patchable s)
    {t : GK K →* rootsOfUnity m qbar} {p' : ℕ} [Fact p'.Prime] (ι' : qbar →+* Qpbar p')
    (hv : finPlace K ι = finPlace K ι') (h : Match L s t ι') : Match L s t ι := by
  obtain rfl : p = p' := (resPrime_finPlace K ι).symm.trans (by rw [hv]; exact resPrime_finPlace ..)
  obtain ⟨u, σ, e⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp hv)
  intro g hg
  let g' : localInertia K ι' := ⟨u * g.val * u⁻¹, by
    rw [← e, mem_localInertia_post, localInertia_pre]
    simp [mul_assoc]⟩
  have r : resQ ι' g' = (σ : GQ)⁻¹ * resQ ι g * σ := by
    change resQ ι' (u * g.val * u⁻¹) = _
    rw [← e, resQ_post, resQ_pre]
    simp [mul_assoc]
  rw [hs.equivariant u σ⁻¹ g g' (by intro y; rw [← e]; change _ = u (ι _); simp) rfl,
    ← h g' (by rw [r]; exact Subgroup.Normal.conj_mem' inferInstance _ hg _),
    show resK K ι' ⟨g', _⟩ = σ⁻¹ * resK K ι ⟨g, g.prop.2⟩ * σ from Subtype.ext r,
    map_mul, map_mul, map_inv]
  simp

end

private lemma ready_patch (rd : Ready K N) (hN : 0 < N) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Patch K L N := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨S₀, fin₀, clears₀⟩ := Idele.exists_clears K
  let S := S₀ ∪ (Subtype.val ⁻¹' N.primeFactors)
  have finS : S.Finite := fin₀.union (N.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn)
  have clears : Idele.Clears K S := clears₀.mono Set.subset_union_left
  have h : ∀ᶠ σ in 𝓝 (1 : GQ), ∀ v : FinPlace K, v.resPrime ∈ S → Quiet K N (pointAt v) σ :=
    (eventually_all_finite (over_fin finS)).mpr fun v _ => quiet (pointAt v) rd
  obtain ⟨L, hL, gal, le, hq⟩ := exists_galois_GK_subset K h
  refine ⟨L, hL, le, fun m hm s hs => ?_⟩
  let : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := rd.root hm
  choose y small ok using (fun v : FinPlace K =>
    at_one (pointAt v) hζ hs hm (finPlace_pointAt v) (v.resPrime ∈ S)
      (L := L) (fun hv _ hg => hq hg v hv)
      (fun hv hp => hv (.inr (Nat.mem_primeFactors.mpr ⟨v.resPrime.prop, hp, hN.ne'⟩))))
  have tend : Tendsto (FinPlace.resPrime (K := K)) cofinite cofinite := fun _ hf => over_fin hf
  let Y : Idele K := ⟨Place.rec (fun _ => 1) y, eventually_iff_fin.mpr
    ((tend.eventually hs.almost).mono fun v hv =>
      show y v ∈ (fin v).subgroup from (small v (hv _)).symm ▸ one_mem _)⟩
  obtain ⟨z, hz, x, e⟩ := clears.factor Y
  have matchOne (v : FinPlace K) : Match L s (kum hζ x) (pointAt v) := ok v x fun hv => by
    have ee : y v = z (fin v) * (fin v).algebraUnits x := congrArg (Idele.eval (fin v)) e
    rw [ee, mul_div_cancel_right]
    exact Idele.mem_level.mp hz _ ((fin_mem_places v).not.mpr hv)
  refine ⟨kum hζ x, ?_, fun {_} _ ι g hg =>
    move ι hs _ (finPlace_pointAt (finPlace K ι)).symm (matchOne _) g hg⟩
  exact mem_of_superset ((symbol hζ x).isOpen_ker.mem_nhds (one_mem _)) fun _ hg =>
    Subtype.ext (Units.ext hg)

public theorem Theory.assemblyStep (hass : CFT.HasseNorm) : Theory where
  exists_ready _ _ _ hN := ready hN
  exists_works _ _ _ hN rd := by
    obtain ⟨L, F, le, patch⟩ := ready_patch rd hN
    exact ⟨L, F, le, patch.works rd hass⟩

end OAI.NumberTheory.Transcendence.Arith.CentralLift
