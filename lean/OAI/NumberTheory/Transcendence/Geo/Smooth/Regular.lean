module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

@[expose] public section
noncomputable section

open IsLocalRing

section
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {ι : Type*}

/-- Embedding dimension, intended for Noetherian local rings. -/
def IsLocalRing.embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (CotangentSpace R)

/-- Represent a local equation in the cotangent space. -/
abbrev IsLocalRing.jet (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal R →ₗ[R] CotangentSpace R :=
  (maximalIdeal R).toCotangent

namespace Ideal

/-- Image of an ideal in m/m² (if I=⊤, use m). -/
def cotangentImage (I : Ideal R) : Submodule (IsLocalRing.ResidueField R) (CotangentSpace R) :=
  Submodule.span _ ((Submodule.comap (maximalIdeal R).subtype I).map (jet R) : Set (CotangentSpace R))

lemma restrictScalars_cotangentImage (I : Ideal R) :
    I.cotangentImage.restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype I).map (jet R) := by
  rw [cotangentImage, Submodule.restrictScalars_span, Submodule.span_eq]
  exact residue_surjective

lemma mem_cotangentImage {I : Ideal R} {v : CotangentSpace R} :
    v ∈ I.cotangentImage ↔ ∃ x : maximalIdeal R, x.val ∈ I ∧ jet R x = v := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_cotangentImage]
  rfl

abbrev cotangentRank (I : Ideal R) :=
  Module.finrank (IsLocalRing.ResidueField R) I.cotangentImage

lemma cotangentImage_span (s : Set (maximalIdeal R)) :
    (span ((maximalIdeal R).subtype '' s)).cotangentImage =
      Submodule.span _ (jet R '' s) := by
  apply Submodule.restrictScalars_injective R
  rw [restrictScalars_cotangentImage, span, ← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
    Submodule.restrictScalars_span, Submodule.map_span]
  exact residue_surjective

lemma cotangentImage_span_range (x : ι → maximalIdeal R) :
    (span (Set.range fun i => (x i).val)).cotangentImage =
      Submodule.span _ (Set.range fun i => jet R (x i)) := by
  simpa only [← Set.range_comp] using! cotangentImage_span (Set.range x)

lemma cotangentRank_span_singleton {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) :
    (span {x}).cotangentRank = 1 := by
  let v : maximalIdeal R := ⟨x,hx⟩
  have e := cotangentImage_span ({v})
  rw [Set.image_singleton, Set.image_singleton] at e
  rw [cotangentRank, show x = (maximalIdeal R).subtype v from rfl, e]
  exact finrank_span_singleton ((toCotangent_eq_zero _ v).not.mpr hx')

end Ideal

namespace IsLocalRing

private lemma jet_length (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (CotangentSpace R) = embeddingDim R := by
  rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank]
  rfl

lemma embeddingDim_eq [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    embeddingDim R = (RingHom.ker f).cotangentRank + embeddingDim S := by
  let := f.toAlgebra
  have halg : Function.Surjective (algebraMap R S) := hf
  have he : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    ((local_hom_TFAE _).out 1 5).mp (IsLocalHom.of_surjective _ halg)
  have hk : RingHom.ker (algebraMap R S) ≤ maximalIdeal R := by
    rw [← he]
    exact Ideal.comap_mono bot_le
  have he' := he.trans (sup_eq_right.mpr hk).symm
  let T := (RingHom.ker f).cotangentImage
  have hlen := Module.length_eq_add_of_exact (T.restrictScalars R).subtype _
    (Submodule.injective_subtype _) (Ideal.mapCotangent_surjective_of_comap_eq halg he') (by
      rw [LinearMap.exact_iff, Ideal.mapCotangent_ker_of_surjective halg he',
        Submodule.range_subtype, inf_eq_left.mpr hk]
      exact (Ideal.restrictScalars_cotangentImage _).symm)
  change _ = Module.length R T + Module.length R (CotangentSpace S) at hlen
  rw [jet_length, Module.length_eq_of_surjective (M := CotangentSpace S) halg, jet_length,
    Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank] at hlen
  exact_mod_cast hlen

lemma embeddingDim_quotient [IsNoetherianRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    embeddingDim R = I.cotangentRank + embeddingDim (R ⧸ I) := by
  rw [embeddingDim_eq (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.mk_ker]

lemma embeddingDim_quotient_singleton [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    embeddingDim R = 1 + embeddingDim (R ⧸ Ideal.span {x}) := by
  rw [embeddingDim_quotient (Ideal.span {x}), Ideal.cotangentRank_span_singleton hx hx']

lemma embeddingDim_eq_spanFinrank (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : embeddingDim R = (maximalIdeal R).spanFinrank :=
  (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _).symm

lemma height_le_embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    (maximalIdeal R).height ≤ embeddingDim R := by
  rw [embeddingDim_eq_spanFinrank]
  exact Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top'

lemma regular_iff (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ (maximalIdeal R).height = embeddingDim R := by
  rw [isRegularLocalRing_iff R, ← maximalIdeal_height_eq_ringKrullDim,
    embeddingDim_eq_spanFinrank, ← WithBot.coe_natCast, WithBot.coe_eq_coe]
  exact eq_comm

lemma height_le_height_add_spanFinrank [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) :
    (maximalIdeal R).height ≤ (maximalIdeal S).height + (RingHom.ker f).spanFinrank := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_natCast,
    maximalIdeal_height_eq_ringKrullDim (R := S),
    ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  exact height_le_ringKrullDim_quotient_add_spanFinrank
    (le_maximalIdeal (RingHom.ker_ne_top f))

lemma quotient_of_ne_top (I : Ideal R) (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr h
  exact .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end IsLocalRing

end

namespace IsRegularLocalRing

variable {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]

variable [IsRegularLocalRing R]

lemma of_surjective [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : (RingHom.ker f).spanFinrank ≤ (RingHom.ker f).cotangentRank) :
    IsRegularLocalRing S := by
  have := isNoetherianRing_of_surjective R S f hf
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  have g := height_le_height_add_spanFinrank f hf
  rw [(regular_iff _).mp ‹_›, embeddingDim_eq f hf, Nat.cast_add, add_comm] at g
  exact (ENat.add_le_add_iff_right (by simp)).mp
    (g.trans (add_le_add le_rfl (Nat.cast_le.mpr h)))

lemma quotient (I : Ideal R) (hI : I ≠ ⊤) (h : I.spanFinrank ≤ I.cotangentRank) :
    IsRegularLocalRing (R ⧸ I) := by
  have := quotient_of_ne_top _ hI
  apply of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

lemma quotient_singleton {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  apply quotient _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  rw [Ideal.cotangentRank_span_singleton hx hx', ← Set.ncard_singleton x]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)

lemma quotient_span [Finite ι] (x : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => jet R (x i))) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range fun i => (x i).val)) := by
  let := Fintype.ofFinite ι
  apply quotient _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => (x i).property)))
  rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card h]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

end IsRegularLocalRing

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma embeddingDim_eq_zero_iff : embeddingDim R = 0 ↔ IsField R :=
  finrank_cotangentSpace_eq_zero_iff

lemma exists_jet_avoiding (hR : ¬ IsField R) (s : Set (Ideal R))
    (hs : s.Finite) (hp : ∀ p ∈ s, p.IsPrime)
    (hne : maximalIdeal R ∉ s) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ s, x ∉ p := by
  let m := maximalIdeal R
  let q := m^2
  have hmq : ¬ m ≤ q := by
    intro h
    have : m = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
        (by simpa [q,sq] using h)
        (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact hR (isField_iff_maximalIdeal_eq.mpr this)
  have h : ¬ (m : Set R) ⊆ ⋃ p ∈ insert q s, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite (hs.insert _) (f := fun p => p) q q
      (fun i hi hi' _ => hp i (Or.resolve_left hi hi'))]
    rintro ⟨p, rfl|hp', hmp⟩
    · exact hmq hmp
    · exact hne ((maximalIdeal.isMaximal R).eq_of_le (hp _ hp').ne_top hmp ▸ hp')
  simpa [Set.subset_def,q,m] using h

end IsLocalRing

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

lemma exists_parameter (hR : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  refine exists_jet_avoiding R hR _ (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥)
    (fun p hp => hp.1.1) ?_
  rw [← Ideal.height_eq_zero_iff, (regular_iff R).mp ‹_›, Nat.cast_eq_zero,
    embeddingDim_eq_zero_iff]
  exact hR

/-- Regular local rings are domains. Not an instance, to avoid loops. -/
theorem isDomain : IsDomain R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n IH =>
    by_cases hR : IsField R
    · exact hR.isDomain
    obtain ⟨x,hx,hx',hav⟩ := exists_parameter R hR
    let J := Ideal.span ({x} : Set R)
    have : IsRegularLocalRing (R ⧸ J) := quotient_singleton hx hx'
    have hlt : embeddingDim (R ⧸ J) < n := by
      rw [← hn, embeddingDim_quotient_singleton x hx hx']
      exact Nat.lt_add_of_pos_left Nat.one_pos
    have dom := IH _ hlt (R ⧸ J) rfl
    have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ J)
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        p.fg_of_isNoetherianRing _ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hpJ ha)
      exact Ideal.mul_mem_mul hx ((hp.1.1.mem_or_mem ha).resolve_left (hav _ hp))
    have : NoZeroDivisors R :=
      ⟨fun {a b} e => (show (⊥ : Ideal R).IsPrime from hp0 ▸ hp.1.1).mem_or_mem e⟩
    exact NoZeroDivisors.to_isDomain _

lemma dim_eq : ringKrullDim R = embeddingDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim, (regular_iff R).mp ‹_›, WithBot.coe_natCast]

variable {R} {S : Type*} [CommRing S] [IsRegularLocalRing S]

lemma injective_of_embeddingDim_le (f : R →+* S) (hf : Function.Surjective f)
    (h : embeddingDim R ≤ embeddingDim S) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra hne
  have := isDomain R
  have g := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hx
  rw [dim_eq, dim_eq] at g
  have : embeddingDim S + 1 ≤ embeddingDim R := by exact_mod_cast g
  omega

lemma ker_eq_span {ι : Type*} [Finite ι] (f : R →+* S) (hf : Function.Surjective f)
    (x : ι → maximalIdeal R) (hx : ∀ i, f (x i) = 0)
    (hli : LinearIndependent (ResidueField R) (fun i => jet R (x i)))
    (hc : Nat.card ι = (RingHom.ker f).cotangentRank) :
    RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) := by
  let J := Ideal.span (Set.range fun i => (x i).val)
  have hle : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have : IsRegularLocalRing (R ⧸ J) := quotient_span x hli
  let g := Ideal.Quotient.lift J f hle
  have hg : Function.Surjective g := by
    rintro y
    obtain ⟨a,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk J a,rfl⟩
  let := Fintype.ofFinite ι
  have hd : embeddingDim (R ⧸ J) = embeddingDim S := by
    have e : J.cotangentRank = (RingHom.ker f).cotangentRank := by
      rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hli,
        ← Nat.card_eq_fintype_card, hc]
    have h₁ := embeddingDim_eq f hf
    have h₂ := embeddingDim_quotient J
    omega
  refine le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
  exact injective_of_embeddingDim_le g hg hd.le (ha.trans (map_zero g).symm)

/-- A regular quotient is cut out by part of a regular system of parameters. -/
lemma exists_ker_eq_span (f : R →+* S) (hf : Function.Surjective f) :
    ∃ x : Fin (RingHom.ker f).cotangentRank → maximalIdeal R,
      RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) ∧
      LinearIndependent (ResidueField R) (fun i => jet R (x i)) := by
  let B := Module.finBasis (ResidueField R) (RingHom.ker f).cotangentImage
  choose x hx hx' using fun i => Ideal.mem_cotangentImage.mp (B i).property
  have hl : LinearIndependent (ResidueField R) (fun i => jet R (x i)) := by
    rw [show (fun i => jet R (x i)) = _ from funext hx']
    exact B.linearIndependent.map' (RingHom.ker f).cotangentImage.subtype (by simp)
  exact ⟨x,ker_eq_span f hf x hx hl (Nat.card_fin _),hl⟩

end IsRegularLocalRing

lemma Ideal.cotangentRank_le {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hf : Submodule.FG I) (hn : I ≠ ⊤) :
    I.cotangentRank ≤ I.spanFinrank := by
  let x (i : I.generators) : maximalIdeal R := ⟨i.val,
    le_maximalIdeal hn (I.span_generators.le (Submodule.subset_span i.property))⟩
  have e : Ideal.span (Set.range fun i => (x i).val) = I := by
    change Ideal.span (Set.range (Subtype.val : I.generators → R)) = I
    rw [Subtype.range_coe]
    exact I.span_generators
  let := hf.finite_generators.fintype
  classical
  rw [Ideal.cotangentRank, ← hf.generators_ncard]
  conv_lhs => rw [← e, Ideal.cotangentImage_span_range]
  refine (finrank_span_le_card _).trans ?_
  rw [← Set.ncard_eq_toFinset_card', ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

namespace IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

lemma embeddingDim_mono_of_le_map [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (h : (maximalIdeal R).map f = maximalIdeal S) :
    embeddingDim S ≤ embeddingDim R := by
  rw [embeddingDim_eq_spanFinrank, embeddingDim_eq_spanFinrank, ← h]
  exact Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal R).fg_of_isNoetherianRing

lemma height_map_eq_add [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] [h : IsLocalHom (algebraMap R S)]
    [IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    (maximalIdeal S).height = (maximalIdeal R).height +
      (maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S))).height := by
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨Eq.symm (((local_hom_TFAE (algebraMap R S)).out 1 5).mp h)⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal S)]
  let q := Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))
  have he := ((local_hom_TFAE q).out 1 5).mp
    (IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective)
  rw [← he, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]

end IsLocalRing

lemma IsRegularLocalRing.ascend (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsRegularLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    [h : IsLocalHom (algebraMap R S)] [Algebra.HasGoingDown R S]
    [h' : IsRegularLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    IsRegularLocalRing S := by
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  let I := (maximalIdeal R).map (algebraMap R S)
  rw [height_map_eq_add (R := R), embeddingDim_quotient I, Nat.cast_add,
    (regular_iff R).mp ‹_›, (regular_iff _).mp h']
  refine add_le_add (Nat.cast_le.mpr ?_) le_rfl
  rw [embeddingDim_eq_spanFinrank]
  refine (I.cotangentRank_le I.fg_of_isNoetherianRing ?_).trans
    (Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal R).fg_of_isNoetherianRing)
  exact Ideal.Quotient.nontrivial_iff.mp inferInstance

open scoped nonZeroDivisors in
lemma IsRegularLocalRing.of_quotient_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {x : R} (hx : x ∈ R⁰)
    [h : IsRegularLocalRing (R ⧸ Ideal.span {x})] : IsRegularLocalRing R := by
  let I := Ideal.span ({x} : Set R)
  have he : I.cotangentRank ≤ 1 :=
    (I.cotangentRank_le I.fg_of_isNoetherianRing (Ideal.Quotient.nontrivial_iff.mp inferInstance)).trans
      (by simpa using! Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x))
  apply of_spanFinrank_maximalIdeal_le
  have hd := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hx (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)))
  rw [← embeddingDim_eq_spanFinrank, embeddingDim_quotient I, add_comm, Nat.cast_add,
    ← IsRegularLocalRing.dim_eq]
  exact le_trans (add_le_add le_rfl (by exact_mod_cast he)) hd
