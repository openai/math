module

public import OAI.NumberTheory.Transcendence.Shared.CohenMacaulay
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.RingHom.Flat
import OAI.NumberTheory.Transcendence.Geo.An.PrincipalFlat
import Mathlib.RingTheory.Regular.LinearMap

/-!
# Normality, Serre and miracle flatness

For Noetherian local rings.
* `CohenMacaulay.domain` / `.normal`: Cohen–Macaulay rings that are domains /
  normal in codimension 1 are domains / normal.
* `of_normal`: converse to the CM part for dimension ≤2.
* `miracle`: miracle flatness.
Used for normality of the modular curve models and for local deformation rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared

namespace CohenMacaulay

open RingTheory IsLocalRing Function
open scoped Pointwise nonZeroDivisors

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

lemma exists_prime_dim {I : Ideal A} (hne : I ≠ ⊤) :
    ∃ p : Ideal A, p.IsPrime ∧ I ≤ p ∧ ringKrullDim (A ⧸ p) = ringKrullDim (A ⧸ I) := by
  have := quotient_of_ne_top I hne
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf : StrictMono f := Monotone.strictMono_of_injective
    (fun _ _ h => Ideal.comap_mono h)
    (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  let l := LTSeries.longestOf (PrimeSpectrum (A ⧸ I))
  have le : I ≤ (f l.head).asIdeal := fun x hx =>
    show Ideal.Quotient.mk I x ∈ l.head.asIdeal from
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ l.head.asIdeal.zero_mem
  refine ⟨_, (f l.head).isPrime, le, le_antisymm
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective le)) ?_⟩
  rw [coheight_dim, ringKrullDim, Order.krullDim_eq_length_of_finiteDimensionalOrder,
    ← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact Order.length_le_coheight_head.trans (Order.coheight_le_coheight_apply_of_strictMono f hf _)

private lemma pair (h : CohenMacaulay A) {I : Ideal A} (hne : I ≠ ⊤)
    (hI : ∀ p : Ideal A, p.IsPrime → p.height ≤ 1 → ¬ I ≤ p) :
    ∃ x ∈ I, x ∈ A⁰ ∧ ∃ y ∈ I, ∀ z : A, x ∣ y*z → x ∣ z := by
  obtain ⟨p,hp,le,dim⟩ := exists_prime_dim hne
  have ht : 1 < p.height := lt_of_not_ge (fun h => hI p hp h le)
  obtain ⟨l,hl,hm,len⟩ := h.exists_regular (n := 2) hne (by
    rw [← dim]
    refine (add_le_add_right ?_ _).trans (dim_height_le p)
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    exact (ENat.add_one_le_iff ENat.one_ne_top).mpr ht)
  obtain - | ⟨x, - | ⟨y,t⟩⟩ := l <;> try simp at len
  rw [cons, List.map_cons, cons] at hl
  rw [Ideal.ofList_cons, Ideal.ofList_cons, sup_le_iff, sup_le_iff] at hm
  refine ⟨x, hm.1 (Ideal.subset_span rfl), hl.1, y, hm.2.1 (Ideal.subset_span rfl), ?_⟩
  intro z
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact hl.2.1.1 _

theorem domain (h : CohenMacaulay A)
    (good : ∀ p : Ideal A, [p.IsPrime] → p.height ≤ 1 → IsDomain (Localization.AtPrime p)) :
    IsDomain A := by
  suffices NoZeroDivisors A from NoZeroDivisors.to_isDomain A
  constructor
  intro a b hab
  by_contra! hz
  let I := (Ideal.span ({a} : Set A)).annihilator
  have mem (x) : x ∈ I ↔ x * a = 0 := Submodule.mem_annihilator_span_singleton a x
  have hb : b ∈ I := (mem b).mpr ((mul_comm b a).trans hab)
  have mem' {x y} (hx : x ∈ I.annihilator) (hy : y ∈ I) : x * y = 0 :=
    Submodule.mem_annihilator.mp hx y hy
  have ne : I ⊔ I.annihilator ≠ ⊤ := by
    refine ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (sup_le ?_ ?_ : _ ≤ maximalIdeal A)
    · exact fun x hx u => hz.1 ((show IsUnit x from u).mul_right_eq_zero.mp ((mem x).mp hx))
    · exact fun x hx u => hz.2 ((show IsUnit x from u).mul_right_eq_zero.mp (mem' hx hb))
  have low (p : Ideal A) (hp : p.IsPrime) (ht : p.height ≤ 1) : ¬ I ⊔ I.annihilator ≤ p := by
    rw [sup_le_iff]
    rintro ⟨h₁,h₂⟩
    have hs : (⟨p,hp⟩ : PrimeSpectrum A) ∈ Module.support A I :=
      Module.mem_support_iff_of_finite.mpr h₂
    obtain ⟨c,hc⟩ := Module.mem_support_iff'.mp hs
    let f := algebraMap A (Localization.AtPrime p)
    have := good p ht
    have : f c * f a = 0 := by rw [← map_mul, (mem _).mp c.property, map_zero]
    rcases mul_eq_zero.mp this with z | z
    · obtain ⟨u,hu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl ..).mp z
      exact hc u u.property (Subtype.ext hu)
    · obtain ⟨u,hu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl ..).mp z
      exact u.property (h₁ ((mem _).mpr hu))
  obtain ⟨x,hx,reg,y,hy,div⟩ := h.pair ne low
  obtain ⟨r,hr,s,hs,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,ht,u,hu,he'⟩ := Submodule.mem_sup.mp hy
  obtain ⟨e,heq⟩ := div r ⟨t,by rw [← he', ← he, add_mul, add_mul, mem' hu hr, mem' hs ht, mul_comm t]⟩
  rcases isUnit_or_isUnit_one_sub_self e with h | h
  · exact hz.1 (h.mul_right_eq_zero.mp (reg.1 _ (by rw [← mul_assoc, ← heq, (mem _).mp hr])))
  · have heq' : x * (1-e) = s := by rw [mul_sub, mul_one, ← heq, ← he, add_sub_cancel_left]
    exact hz.2 (h.mul_right_eq_zero.mp (reg.1 _ (by rw [← mul_assoc, heq', mem' hs hb])))

theorem normal (h : CohenMacaulay A)
    (good : ∀ p : Ideal A, [p.IsPrime] → p.height ≤ 1 →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have dom := h.domain (fun p _ hp => (good p hp).1)
  refine ⟨dom, (isIntegrallyClosed_iff (FractionRing A)).mpr ?_⟩
  intro z hz
  let f := algebraMap A (FractionRing A)
  let I := (Algebra.linearMap A (FractionRing A)).range.colon {z}
  have mem (x) : x ∈ I ↔ ∃ a, f a = f x * z := by
    unfold I
    rw [Submodule.mem_colon_singleton, Algebra.smul_def]
    rfl
  by_cases ne : I = ⊤
  · exact (map_one f ▸ one_mul z) ▸ ((mem 1).mp (ne.symm ▸ trivial))
  have low (p : Ideal A) (hp : p.IsPrime) (ht : p.height ≤ 1) : ¬ I ≤ p := by
    obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp (good p ht).2 hz.tower_top
    obtain ⟨u,hu⟩ := IsLocalization.surj p.primeCompl w
    exact fun le => u.2.property (le ((mem _).mpr ⟨u.1, by
      simp only [f, IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (FractionRing A),
        ← hu, map_mul, hw, mul_comm z]⟩))
  obtain ⟨x,hx,reg,y,hy,div⟩ := h.pair ne low
  obtain ⟨a,ha⟩ := (mem x).mp hx
  obtain ⟨b,hb⟩ := (mem y).mp hy
  have inj : Injective f := IsFractionRing.injective ..
  obtain ⟨c,hc⟩ := div a ⟨b, inj (by rw [map_mul, map_mul, ha, hb, mul_left_comm])⟩
  exact ⟨c, (IsLocalization.map_units (M := A⁰) (FractionRing A) ⟨x,reg⟩).mul_left_cancel
    ((map_mul f x c).symm.trans (hc ▸ ha))⟩

theorem normal_iff_regular (hd : ringKrullDim A ≤ 1) :
    IsDomain A ∧ IsIntegrallyClosed A ↔ IsRegularLocalRing A := by
  constructor
  · rintro ⟨_,hc⟩
    have : IsPrincipalIdealRing A :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 4 1 rfl rfl).mp ⟨hc, fun p h hp =>
        eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.mp (Ring.krullDimLE_iff.mpr hd) p h hp)⟩
    infer_instance
  · intro h
    have := IsRegularLocalRing.isDomain A
    rw [IsRegularLocalRing.dim_eq, Nat.cast_le_one] at hd
    exact ⟨‹_›, (((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 6 4 rfl rfl).mp hd).1⟩

section Depth

variable [IsDomain A] [IsIntegrallyClosed A]

-- Same determinantal trick as Mathlib's maximalIdeal_isPrincipal_of_isDedekindDomain.
private lemma hartogs (hd : 1 < ringKrullDim A) (z : FractionRing A)
    (hz : ∀ a ∈ maximalIdeal A, ∃ b, algebraMap A (FractionRing A) b = a • z) :
    ∃ c, algebraMap A (FractionRing A) c = z := by
  let f := algebraMap A (FractionRing A)
  have inj : Injective f := IsFractionRing.injective ..
  let m := maximalIdeal A
  let n := Submodule.map (Algebra.linearMap A (FractionRing A)) m
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine isIntegral_of_smul_mem_submodule n ?_ ((show Submodule.FG m from m.fg_of_isNoetherianRing).map _) z ?_
  · intro hn
    have : m = ⊥ := (Submodule.map_injective_of_injective
      (f := Algebra.linearMap A (FractionRing A)) inj)
        (hn.trans (Submodule.map_bot _).symm)
    rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr this)] at hd
    exact hd.not_ge zero_le_one
  rintro - ⟨a,ha,rfl⟩
  obtain ⟨b,hb⟩ := hz a ha
  rw [Algebra.smul_def, mul_comm] at hb
  refine ⟨b, ?_, hb⟩
  intro u
  have he : m = Ideal.span {a} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    intro x hx
    obtain ⟨y,hy⟩ := hz x hx
    rw [Algebra.smul_def, mul_comm] at hy
    apply ((Ideal.span {a}).unit_mul_mem_iff_mem u).mp
    exact Ideal.mem_span_singleton'.mpr ⟨y, inj (by
      simp only [f, map_mul, hb, hy]; exact mul_right_comm ..)⟩
  rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_one, WithBot.coe_lt_coe] at hd
  have : m.IsPrincipal := ⟨a, he⟩
  exact hd.not_ge (m.height_le_one_of_isPrincipal_of_mem_minimalPrimes m ⟨⟨inferInstance,le_rfl⟩,
    fun _ h _ => h.2⟩)

lemma of_normal (hd : ringKrullDim A ≤ 2) : CohenMacaulay A := by
  rcases le_or_gt (ringKrullDim A) 1 with h | h
  · have := (normal_iff_regular h).mp ⟨inferInstance,inferInstance⟩
    exact of_regular _
  have dim : ringKrullDim A = 2 := le_antisymm hd (ENat.WithBot.add_one_le_iff.mpr h)
  have ne : maximalIdeal A ≠ ⊥ := fun he => h.not_ge
    (le_of_eq_of_le (ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr he)) zero_le_one)
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have hr := mem_nonZeroDivisors_iff_ne_zero.mpr hx'
  let B := A ⧸ Ideal.span {x}
  have : IsLocalRing B := singleton_local hx
  let f := algebraMap A (FractionRing A)
  have inj : Injective f := IsFractionRing.injective ..
  have zero : Subsingleton ((B ⧸ maximalIdeal B) →ₗ[B] B) := by
    refine subsingleton_of_forall_eq 0 fun g => LinearMap.ext fun c => ?_
    let q := algebraMap A B
    have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    obtain ⟨y,hy⟩ : ∃ y, q y = g c := Ideal.Quotient.mk_surjective _
    have hn : f x ≠ 0 := (map_ne_zero_iff _ inj).mpr hx'
    obtain ⟨d,hd⟩ := hartogs h (f y / f x) (by
      intro a ha
      have ha' : q (a*y) = 0 := by
        rw [map_mul, hy, ← smul_eq_mul, ← g.map_smul, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
            (map_nonunit q _ ha), zero_mul, map_zero]
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha')
      refine ⟨b, ?_⟩
      rw [Algebra.smul_def, ← mul_div_assoc]
      change f b = f a * f y / f x
      rw [← map_mul, ← hb, map_mul, mul_div_cancel_right₀ _ hn])
    rw [← hy]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr
      ⟨d, inj (by rw [map_mul]; exact (eq_div_iff hn).mp hd)⟩)
  obtain ⟨y,hy,hr'⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp zero
  rw [Ideal.annihilator_quotient] at hy
  have := singleton_local hy
  apply of_quotient_singleton hx hr
  apply of_quotient_singleton hy (regular_mem.mp hr')
  apply of_zero
  rw [← ENat.WithBot.add_one_cancel, singleton_dim hy (regular_mem.mp hr'), zero_add]
  exact ENat.WithBot.add_one_cancel.mp ((singleton_dim hx hr).trans dim)

end Depth

lemma flat_of_regular {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (f : A →+* B) (l : List A) (hm : Ideal.ofList l = maximalIdeal A)
    (hr : Sequence.IsRegular B (l.map f)) :
    f.Flat := by
  induction n : l.length generalizing A B with
  | zero =>
    rw [List.length_eq_zero_iff.mp n, Ideal.ofList_nil] at hm
    exact .of_isField (isField_iff_maximalIdeal_eq.mpr hm.symm) _
  | succ n ih =>
    obtain - | ⟨x,l⟩ := l
    · simp at n
    have hx := hm.le (Ideal.subset_span List.mem_cons_self)
    rw [List.map_cons] at hr
    have hy := le_maximalIdeal (ofList_ne_top hr) (Ideal.subset_span List.mem_cons_self)
    have := singleton_local hx
    have := singleton_local hy
    obtain ⟨reg,hr'⟩ := (cons ..).mp hr
    let q := Ideal.Quotient.mk (Ideal.span {x})
    let g := Ideal.quotientMap (Ideal.span {f x}) f
      (I := Ideal.span {x}) ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl))
    apply RingHom.Flat.of_principal x q (Ideal.Quotient.mk (Ideal.span {f x}))
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (g := g) (RingHom.ext fun _ => rfl)
      Ideal.mk_ker.le Ideal.mk_ker.le (regular_mem.mpr reg)
      (maximalIdeal_le_jacobson _ hy)
    refine ih g (l.map q) ?_ ?_ (by simpa using n)
    · rw [← Ideal.map_ofList, ← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
        ← hm, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    · rw [List.map_map] at hr' ⊢
      exact hr'

theorem miracle (h : CohenMacaulay A) {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (f : R →+* A) [IsLocalHom f]
    (hd : ringKrullDim R + ringKrullDim (A ⧸ (maximalIdeal R).map f) ≤ ringKrullDim A) :
    f.Flat := by
  obtain ⟨l,hm,hlen⟩ := exists_ofList (maximalIdeal R)
  refine flat_of_regular f l hm (h.regular ?_ ?_).1
  · rw [← Ideal.map_ofList, hm]
    exact ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (map_maximalIdeal_le _)
  · rwa [← Ideal.map_ofList, hm, List.length_map, hlen, IsRegularLocalRing.spanFinrank_maximalIdeal,
      add_comm]

end CohenMacaulay

end OAI.NumberTheory.Transcendence.Shared
