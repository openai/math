module

public import OAI.NumberTheory.Langlands.ImagSplit
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.PrimeFact
import OAI.NumberTheory.Langlands.AbsTensor
import OAI.NumberTheory.Langlands.Place.OfEmb

/-!
# Places of an imaginary quadratic
-/

namespace OAI.NumberTheory.Langlands

open Function Module

variable {F : Type} [Field F] [NumberField F]

private noncomputable def d {p : Nat.Primes} (v : AbovePrime F p) : ℕ :=
  finrank ℚ_[p.val] v.val.Comp

private theorem sum_d (p : Nat.Primes) (h : ImagQuad F) :
    ∑ v : AbovePrime F p, d v = 2 :=
  (padicPlaceFamily F p).sum_finrank.trans h.1

private theorem d_pos {p : Nat.Primes} (v : AbovePrime F p) : 0 < d v := finrank_pos

public theorem ImagQuad.card_above_le (h : ImagQuad F) (p : Nat.Primes) :
    Fintype.card (AbovePrime F p) ≤ 2 := by
  rw [← sum_d p h]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (AbovePrime F p)))
    (f := fun _ => 1) (g := d) (fun v _ => d_pos v)


private theorem d_eq_one {p : Nat.Primes} (h : ImagQuad F)
    (hp : 1 < Fintype.card (AbovePrime F p)) (v : AbovePrime F p) : d v = 1 := by
  by_contra hne
  have : (∑ _ : AbovePrime F p, (1:ℕ)) < ∑ u : AbovePrime F p, d u :=
    Finset.sum_lt_sum (fun u _ => d_pos u) ⟨v, Finset.mem_univ _, lt_of_le_of_ne (d_pos v) (Ne.symm hne)⟩
  simp [sum_d p h] at this
  omega

private theorem card_gt_one {p : Nat.Primes} (h : ImagSplit F p.val) :
    1 < Fintype.card (AbovePrime F p) := by
  obtain ⟨f⟩ := h.2
  obtain ⟨v,hv,vp⟩ := Place.ofLocal_finite f
  have ht : ∀ x, ‖f x‖ = v.toPlace.abv x := fun x => by rw [hv, Place.abv_ofLocal]
  let g := v.toPlace.extend f ht
  have hg : Isometry g := v.toPlace.isometry_extend f ht
  have vp' : v.p = p := by simpa using! vp
  let u : AbovePrime F p := ⟨v,vp'⟩
  let : Fact (v.p.val = p.val) := ⟨congrArg Subtype.val vp'⟩
  have he : LeftInverse g (algebraMap ℚ_[p.val] v.Comp) := by
    intro x
    refine (Padic.denseRange_ratCast _).induction_on x (isClosed_eq
      (hg.continuous.comp (isometry_algebraMap _ _).continuous) continuous_id') ?_
    simp
  have hd : d u = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨he.injective, fun x => ⟨_, hg.injective (he (g x))⟩⟩

  by_contra! hle
  classical
  have univ : Finset.univ = ({u} : Finset (AbovePrime F p)) :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hle)).symm
  have := sum_d p h.1
  rw [univ, Finset.sum_singleton, hd] at this
  omega

public theorem ImagQuad.split_iff_card (h : ImagQuad F) (p : Nat.Primes) :
    ImagSplit F p.val ↔ Fintype.card (AbovePrime F p) = 2 := by
  refine ⟨fun hs => le_antisymm (h.card_above_le p) (card_gt_one hs), fun hp => ?_⟩
  have ⟨v⟩ : Nonempty (AbovePrime F p) := Fintype.card_pos_iff.mp (by omega)
  let e := RingEquiv.ofBijective (algebraMap ℚ_[p.val] v.val.Comp)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (d_eq_one h (by omega) v))
  exact ⟨h, ⟨e.symm.toRingHom.comp (algebraMap F _)⟩⟩

public theorem ImagQuad.split_iff_two (h : ImagQuad F) (p : Nat.Primes) :
    ImagSplit F p.val ↔ ∃ v w : FinPlace F, v.p = p ∧ w.p = p ∧ v ≠ w := by
  rw [h.split_iff_card]
  have := h.card_above_le p
  rw [show Fintype.card (AbovePrime F p) = 2 ↔ 1 < Fintype.card (AbovePrime F p) by omega,
    Fintype.one_lt_card_iff, Subtype.exists]
  simp only [Subtype.exists, ne_eq, Subtype.mk.injEq]
  simp

public theorem ImagSplit.bijective_padic {v : FinPlace F} (h : ImagSplit F v.p.val) :
    Bijective (algebraMap ℚ_[v.p.val] v.Comp) :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (d_eq_one (p := v.p) h.1 (card_gt_one h) ⟨v,rfl⟩)

/-- Every continuous ring hom into this completion from a complete local
field of characteristic zero, if isometric, is onto. -/
public theorem ImagSplit.bijective_comp {K : Type}
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    {v : FinPlace F} (h : ImagSplit F v.p.val)
    (f : K →+* v.Comp) (hf : Isometry f) : Bijective f := by
  refine ⟨hf.injective, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := h.bijective_padic.surjective x
  refine (Padic.denseRange_ratCast _).induction_on y (hf.isClosedEmbedding.isClosed_range.preimage
    (isometry_algebraMap _ _).continuous) ?_
  exact fun q => ⟨q, by simp⟩

public theorem ImagSplit.bijective_map
    {v : Place ℚ} {w : FinPlace F} (h : ImagSplit F w.p.val)
    (f : ℚ →+* F) (he : w.toPlace.restrict f = v) :
    Bijective (Place.map f he) :=
  h.bijective_comp _ (Place.isometry_map _ _)

end OAI.NumberTheory.Langlands
