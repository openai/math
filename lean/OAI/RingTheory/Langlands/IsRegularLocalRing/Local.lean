module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Regular local rings are domains
-/

public section

open IsLocalRing Function

namespace OAI.RingTheory.Langlands.IsRegularLocalRing
open _root_.IsRegularLocalRing

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

section EmbeddingDimension

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]


lemma length_cotangent :
    Module.length R (CotangentSpace R) = (maximalIdeal R).spanFinrank := by
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← Module.length_eq_finrank]
  exact Module.length_eq_of_surjective residue_surjective

lemma spanFinrank_le_iff (f : R →+* S) (hf : Surjective f) :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal S).spanFinrank ↔
      RingHom.ker f ≤ maximalIdeal R ^ 2 := by
  algebraize [f]
  change Surjective (algebraMap R S) at hf
  have := IsLocalHom.of_surjective _ hf
  have hker : RingHom.ker (algebraMap R S) ≤ maximalIdeal R :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  have eq : (maximalIdeal S).comap (algebraMap R S) =
      RingHom.ker (algebraMap R S) ⊔ maximalIdeal R := by
    rw [maximalIdeal_comap, sup_eq_right.mpr hker]
  have e := Module.length_eq_add_of_exact _ _ Subtype.val_injective
    (Ideal.mapCotangent_surjective_of_comap_eq hf eq) (LinearMap.exact_subtype_ker_map _)
  rw [length_cotangent, Module.length_eq_of_surjective (M := CotangentSpace S) hf,
    length_cotangent] at e
  rw [← Nat.cast_le (α := ℕ∞), e]
  conv_lhs => rhs; rw [← zero_add (↑(maximalIdeal S).spanFinrank : ℕ∞)]
  rw [(ENat.addLECancellable_natCast _).add_le_add_iff_right, nonpos_iff_eq_zero,
    Module.length_eq_zero_iff, Submodule.subsingleton_iff_eq_bot,
    Ideal.mapCotangent_ker_of_surjective hf eq, inf_eq_left.mpr hker,
    ← le_bot_iff, Submodule.map_le_iff_le_comap]
  constructor
  · exact fun h x hx => (Ideal.toCotangent_eq_zero _ ⟨x,hker hx⟩).mp (h hx)
  · exact fun h x hx => (Ideal.toCotangent_eq_zero _ x).mpr (h hx)

end EmbeddingDimension

private lemma cancel : AddLECancellable (1 : WithBot ℕ∞) :=
  (ENat.addLECancellable_natCast 1).withBot

private lemma quot_lower [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
  simpa only [maximalIdeal_height_eq_ringKrullDim] using
    Ideal.height_le_ringKrullDim_quotient_add_one hx

lemma quotient [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  let T := R ⧸ Ideal.span {x}
  have : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  have : IsLocalRing T := of_surjective' _ Ideal.Quotient.mk_surjective
  have h : (↑(maximalIdeal T).spanFinrank : WithBot ℕ∞) + 1 ≤ ringKrullDim R := by
    rw [← spanFinrank_maximalIdeal, ← Nat.cast_add_one, Nat.cast_le, Nat.add_one_le_iff]
    rw [← not_le, spanFinrank_le_iff _ (Ideal.Quotient.mk_surjective),
      Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
    exact hx'
  have h₁ := quot_lower hx
  exact ⟨of_spanFinrank_maximalIdeal_le T (cancel.add_le_add_iff_right.mp (h.trans h₁)),
    le_antisymm ((add_le_add_left (ringKrullDim_le_spanFinrank_maximalIdeal T) _).trans h) h₁⟩


lemma injective_of_dim_le [IsRegularLocalRing R] [IsDomain R] (f : R →+* S)
    (hf : Surjective f) (hd : ringKrullDim R ≤ ringKrullDim S) : Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra h
  have h' : ringKrullDim R + 1 ≤ ringKrullDim R := by
    have hker : Ideal.span {x} ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr hx
    refine le_trans (add_le_add_left (hd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.lift_surjective_of_surjective _ (fun _ ht => hker ht) hf))) _) ?_
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h)
  rw [← spanFinrank_maximalIdeal, ← Nat.cast_add_one, Nat.cast_le] at h'
  exact Nat.not_succ_le_self _ h'

set_option backward.isDefEq.respectTransparency.types false in
private lemma descend [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2)
    [IsRegularLocalRing (R ⧸ Ideal.span {x})] [IsDomain (R ⧸ Ideal.span {x})]
    (hd : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R)
    [IsDomain S] (f : R →+* S) (hf : Surjective f) (hle : ringKrullDim R ≤ ringKrullDim S) :
    Injective f := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S f hf
  have := of_surjective' f hf
  have := IsLocalHom.of_surjective f hf
  have hfx : f x ∈ maximalIdeal S := by rwa [← Ideal.mem_comap, maximalIdeal_comap]
  have hfx0 : f x ≠ 0 := by
    have h : RingHom.ker f ≤ maximalIdeal R ^ 2 := by
      rw [← spanFinrank_le_iff f hf, ← Nat.cast_le (α := WithBot ℕ∞), spanFinrank_maximalIdeal]
      exact hle.trans (ringKrullDim_le_spanFinrank_maximalIdeal _)
    exact fun h0 => hx' (h h0)
  let g := (Ideal.Quotient.mk (Ideal.span {f x})).comp f
  have hk : Ideal.span {x} ≤ RingHom.ker g := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hi := injective_of_dim_le _ (Ideal.Quotient.lift_surjective_of_surjective _
    (f := g) (fun _ ht => hk ht) (Ideal.Quotient.mk_surjective.comp hf))
    (cancel.add_le_add_iff_right.mp (hd.le.trans (hle.trans (quot_lower hfx))))
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
    ?_ (maximalIdeal_le_jacobson _)
  intro y (hy : f y = 0)
  have hgy : g y = 0 := by simp [g, hy]
  have : y ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp (hi (by
    rw [Ideal.Quotient.lift_mk, hgy, map_zero]))
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp this
  rw [map_mul] at hy
  exact Ideal.mul_mem_mul hx ((mul_eq_zero.mp hy).resolve_left hfx0)


lemma exists_ker_param [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (hf : Surjective f) (hlt : ringKrullDim S < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ f x = 0 := by
  rw [← spanFinrank_maximalIdeal, ← spanFinrank_maximalIdeal, Nat.cast_lt, ← not_le,
    spanFinrank_le_iff f hf] at hlt
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hlt
  exact ⟨x, le_maximalIdeal (RingHom.ker_ne_top f) hx, hx', hx⟩

variable (R) in
lemma isDomain [IsRegularLocalRing R] : IsDomain R := by
  suffices ∀ n : ℕ, ringKrullDim R = n → IsDomain R by exact this _ spanFinrank_maximalIdeal.symm
  intro n
  induction n generalizing R with
  | zero =>
    intro he
    rw [← spanFinrank_maximalIdeal, Nat.cast_inj, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      finrank_cotangentSpace_eq_zero_iff] at he
    exact he.isDomain
  | succ n ih =>
    intro he
    have hpos : (n : WithBot ℕ∞) < ringKrullDim R := by rw [he, Nat.cast_lt]; exact n.lt_succ_self
    obtain ⟨x,hx,hx',-⟩ := exists_ker_param (residue R) residue_surjective (by
      simp only [he, ringKrullDim_eq_zero_of_field, Nat.cast_pos, Nat.succ_pos])
    obtain ⟨h,hd⟩ := quotient hx hx'
    have := ih _ (by
      rw [he, Nat.cast_succ] at hd
      exact le_antisymm (cancel.add_le_add_iff_right.mp hd.le) (cancel.add_le_add_iff_right.mp hd.ge))

    rw [ringKrullDim, Order.krullDim_eq_iSup_coheight, lt_iSup_iff] at hpos
    obtain ⟨p,hp⟩ := hpos
    refine Function.Injective.isDomain _ (descend hx hx' hd (Ideal.Quotient.mk p.asIdeal)
      Ideal.Quotient.mk_surjective ?_)
    rw [he, ringKrullDim_quotient]
    change _ ≤ Order.krullDim (Set.Ici p)
    rw [← Order.coheight_eq_krullDim_Ici, ← WithBot.coe_natCast, WithBot.coe_le_coe,
      Nat.cast_succ, ENat.add_one_le_iff (by simp)]
    exact WithBot.coe_lt_coe.mp hp

end OAI.RingTheory.Langlands.IsRegularLocalRing
