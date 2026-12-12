module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper

import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange
import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet

/-!
# Existence theorem via the Kummer case

Assume K contains a primitive n'th root of unity. For sufficiently large
finite S the S-unit group mod n injects into the product of local groups
mod n (`Kummer.exists_detects`), and the cokernel computes the idèle ray
group mod n (unramified outside S). The product has order the square
of the mod-n S-unit group, so the ray group and the S-unit group have
the same order. The latter already yields ray characters via reciprocity
on Kummer characters; hence this is exhaustive.

Then we descend the existence property through a cyclic step. Galois
characters matching a base change are invariant and therefore extend.
Matching the extension leaves a Hecke twist trivial after base change,
handled by the weaker norm-subgroup result. Applying this along a tower
cutting out further characters of the cyclotomic image concludes.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Place Idele Function NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : Set Nat.Primes}
  {n : ℕ} [NeZero n] {ζ : K}

/-! ### Local counts -/

abbrev powers (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).range

lemma powers_open (v : Place K) :
    IsOpen (powers v.Completionˣ n : Set v.Completionˣ) := by
  rcases v with v | v
  · exact Subgroup.isOpen_mono
      (fun x hx => Infinity.exists_pow v x hx (NeZero.ne n)) (Infinity.isOpen_ker_sign v)
  · exact v.isOpen_pow_range (NeZero.ne n)

lemma arch_count_real {v : InfinitePlace K} (hv : v.IsReal)
    (hζ : IsPrimitiveRoot ζ n) :
    (powers (Place.inf v).Completionˣ n).index = n := by
  have he : ∃ a : ℝ, IsPrimitiveRoot a n :=
    ⟨_, (hζ.map_of_injective (algebraMap K _).injective).map_of_injective
      (Infinity.equivReal hv).injective⟩
  obtain ⟨a,ha⟩ := he
  have ha2 : a^2 = 1 := by
    apply (pow_eq_one_iff_of_nonneg (sq_nonneg a) (NeZero.ne n)).mp
    rw [pow_right_comm, ha.pow_eq_one, one_pow]
  rcases (Nat.dvd_prime Nat.prime_two).mp (ha.dvd_of_pow_eq_one _ ha2) with rfl | rfl
  · have : powers (Place.inf v).Completionˣ 1 = ⊤ :=
      top_unique (fun x _ => ⟨x, pow_one x⟩)
    rw [this, Subgroup.index_top]
  · have : powers (Place.inf v).Completionˣ 2 = (Infinity.sign v).ker :=
      Subgroup.ext fun x => (Infinity.sign_square_iff v x).symm
    rw [this, Infinity.index_ker_sign, ite_eq_left hv]

lemma fin_abv (v : FinPlace K) :
    (fin v).abv n = ((v.resPrime.val : ℝ) ^ padicValNat v.resPrime.val n)⁻¹ := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have he := (show PPlace K v.resPrime.val from ⟨v,rfl⟩).abv_ratCast (n : ℚ)
  rw [Rat.cast_natCast, Rat.cast_natCast, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (NeZero.ne n)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast] at he
  exact he

lemma count (v : Place K) (hζ : IsPrimitiveRoot ζ n) :
    ((powers v.Completionˣ n).index : ℝ) * v.abv n ^ v.deg = (n : ℝ)^2 := by
  rcases v with v | v
  · rw [deg_inf, show (Place.inf v).abv n = (n : ℝ) from v.map_natCast n]
    rcases v.isReal_or_isComplex with hv | hv
    · rw [arch_count_real hv hζ, show v.mult = 1 from InfinitePlace.mult_isReal ⟨v,hv⟩,
        pow_one, sq]
    · have : powers (Place.inf v).Completionˣ n = ⊤ :=
        top_unique (fun x _ => Infinity.exists_pow v x (Infinity.sign_complex hv x) (NeZero.ne n))
      rw [this, Subgroup.index_top, Nat.cast_one, one_mul,
        show v.mult = 2 from InfinitePlace.mult_isComplex ⟨v,hv⟩]
  · rw [fin_abv, deg_fin, powers, v.index_pow_range (NeZero.ne n),
      (hζ.map_of_injective (algebraMap K _).injective).card_rootsOfUnity]
    push_cast
    have := v.resPrime.property.pos
    rw [inv_pow]
    field_simp

def atN (n : ℕ) : Set Nat.Primes := {p | p.val ∣ n}

lemma formula [Fintype (places K s)] (hn : atN n ⊆ s) :
    (∏ v : places K s, v.val.abv n ^ v.val.deg) = 1 := by
  rw [← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem
      (f := fun v : Place K => v.abv n ^ v.deg),
    finprod_mem_def, ← finprod_abv_pow_deg (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ places K s
  · rw [Set.mulIndicator_of_mem hv]
  rw [Set.mulIndicator_of_notMem hv]
  rcases v with v | v
  · exact (hv (inf_mem_places _)).elim
  have : ¬ v.resPrime.val ∣ n := fun h => hv ((fin_mem_places v).mpr (hn h))
  rw [fin_abv, padicValNat.eq_zero_of_not_dvd this, pow_zero, inv_one, one_pow]

variable (K s) in
abbrev Locals := (v : places K s) → v.val.Completionˣ

omit [NeZero n] in
lemma powers_locals :
    powers (Locals K s) n = Subgroup.pi Set.univ fun v => powers v.val.Completionˣ n := by
  ext
  simp [Subgroup.mem_pi, powers, MonoidHom.mem_range, funext_iff, Classical.skolem]

lemma open_locals (hs : s.Finite) :
    IsOpen (powers (Locals K s) n : Set (Locals K s)) := by
  have : Finite (places K s) := places_finite hs
  rw [powers_locals]
  exact isOpen_set_pi Set.finite_univ (fun v _ => powers_open v.val)

lemma index_locals (hs : s.Finite) (hn : atN n ⊆ s) (hζ : IsPrimitiveRoot ζ n) :
    (powers (Locals K s) n).index = (n ^ Nat.card (places K s))^2 := by
  let := (places_finite (K := K) hs).fintype
  rw [powers_locals, index_pi_dep]
  apply (Nat.cast_injective (R := ℝ))
  rw [Nat.cast_prod, ← mul_one (∏ _, _), ← formula (K := K) hn,
    ← Finset.prod_mul_distrib]
  simp_rw [fun v => count v hζ]
  rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_pow,
    Nat.card_eq_fintype_card, pow_right_comm]

/-! ### Global unit count -/

abbrev augmentedGroup (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) :=
  Additive (SUnits K s) × ℤ

lemma roots_mem (x : rootsOfUnity n K) : x.val ∈ SUnits K s := by
  refine mem_SUnits.mpr fun v _ =>
    (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne n)).mp ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, show x.val^n = 1 from x.property]
  exact map_one _

lemma card_ker (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (nsmulAddMonoidHom (α := augmentedGroup K s) n).ker = n := by
  refine Eq.trans (Nat.card_congr ?_) hζ.card_rootsOfUnity
  refine { toFun := fun x => ⟨x.val.1.toMul.val, ?_⟩
           invFun := fun y => ⟨(Additive.ofMul ⟨y.val, roots_mem y⟩, 0), ?_⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  · exact congrArg (fun x : augmentedGroup K s => x.1.toMul.val) x.property
  · exact Prod.ext (Additive.toMul.injective (Subtype.ext y.property)) (smul_zero n)
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change 0 = x.val.2
    exact nsmul_right_injective (NeZero.ne n)
      ((smul_zero n).trans (congrArg Prod.snd x.property).symm)

lemma index_units (hs : s.Finite) (hζ : IsPrimitiveRoot ζ n) :
    (powers (SUnits K s) n).index = n ^ Nat.card (places K s) := by
  let := (places_finite (K := K) hs).fintype
  let i := (SUnits.augmented (K := K) (S := s)).toAddMonoidHom
  have : Finite (_ ⧸ i.range) := SUnits.augmented_cokernel_finite
  have h := nsmul_index_of_finite_coker n (nsmul_right_injective (NeZero.ne n))
    i SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [nsmul_index_prod, nsmul_index_pi_const, nsmul_index_int, card_ker hζ] at h
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ (NeZero.ne n) h

/-! ### Ray count -/

variable (K n s) in
def condition : Subgroup (Idele K) :=
  restricted K s ⊓ (powers (Locals K s) n).comap (block (places K s))

abbrev ray (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) (n : ℕ) :=
  condition K s n ⊔ diag.range

omit [NeZero n] in
lemma tail_le_condition : tail (places K s) ≤ condition K s n := by
  intro x hx
  obtain ⟨hr,hb⟩ := mem_tail.mp hx
  refine ⟨hr, ?_⟩
  change block (places K s) x ∈ powers _ _
  rw [hb]
  exact Subgroup.one_mem _

lemma open_ray (hs : s.Finite) : IsOpen (ray K s n : Set (Idele K)) :=
  Subgroup.isOpen_mono le_sup_left
    ((isOpen_level _).inter ((open_locals hs).preimage (continuous_block _)))

omit [NeZero n] in
lemma comap_condition (hs : s.Finite) :
    (condition K s n).comap (packs (places K s) (places_finite hs)) =
      powers (Locals K s) n := by
  refine Subgroup.ext fun x => ?_
  simp [condition, restricted, packs_mem_level]

open Subgroup

lemma index_ray (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n) :
    (ray K s n).index = n ^ Nat.card (places K s) := by
  let T := powers (Locals K s) n
  let f := ((block (places K s)).comp diag).comp (SUnits K s).subtype
  have hpre : T.comap f = powers (SUnits K s) n := by
    refine le_antisymm (fun a ha => hd a ha) ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, (map_pow f a n).symm⟩
  have he := relIndex_mul_index (show T ≤ T ⊔ f.range from le_sup_left)
  rw [relIndex_sup_left, ← index_comap, hpre, index_units hs hζ] at he
  unfold T f at he
  rw [index_locals hs hn hζ, sq, MonoidHom.range_comp, range_subtype] at he
  rw [ray, hc.ray_index hs tail_le_condition inf_le_left, comap_condition hs]
  exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne n)) he

/-! ### Saturation -/

omit [NeZero n] in
lemma mem_ann_ray (hs : s.Finite) {ψ : Hecke K}
    (ht : tail (places K s) ≤ ψ.ker) (hp : ψ^n = 1) :
    ψ ∈ Hecke.ann (ray K s n) := by
  apply Hecke.mem_ann.mpr
  refine sup_le ?_ ?_
  · intro x hx
    refine (packs_block_mem (places_finite hs) ht hx.1).mp ?_
    obtain ⟨a,ha⟩ : block (places K s) x ∈ powers (Locals K s) n := hx.2
    change ψ _ = 1
    rw [← show a^n = _ from ha, map_pow, map_pow, ← ψ.pow_apply, hp]
    rfl
  · rintro _ ⟨a,rfl⟩
    exact ψ.apply_diag a

variable [Reciprocity]

lemma mem_ann_symbol (hs : s.Finite) (hn : atN n ⊆ s)
    (hζ : IsPrimitiveRoot ζ n) (a : SUnits K s) :
    heckeHom (symbol hζ a) ∈ Hecke.ann (ray K s n) := by
  refine mem_ann_ray hs ?_ (by rw [← map_pow, symbol_pow, map_one])
  apply (Hecke.tail_le_ker_iff _ _ inf_mem_places).mpr
  intro v hv
  have hmem := mem_level.mp ((diag_mem_restricted ..).mpr a.property) _ hv
  refine symbol_unramified hζ _ _ (fun h => hv ((fin_mem_places v).mpr (hn h))) ?_
  rw [show v.ord ((fin v).algebraUnits a) = 0 from mem_subgroup_ord.mpr hmem]
  exact dvd_zero _

lemma saturation (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n)
    (ψ : Hecke K) (hp : ψ^n = 1) (ht : tail (places K s) ≤ ψ.ker) :
    ∃ χ, Match χ ψ := by
  have hi := index_ray hs hc hn hd hζ
  have : (ray K s n).FiniteIndex := ⟨by rw [hi]; exact pow_ne_zero _ (NeZero.ne n)⟩
  have ha := (Hecke.card_ann (open_ray hs) le_sup_right).trans hi
  have : Finite (Hecke.ann (ray K s n)) :=
    Nat.finite_of_card_ne_zero (by rw [ha]; exact pow_ne_zero _ (NeZero.ne n))
  let f := (heckeHom.comp (symbol hζ)).comp (SUnits K s).subtype
  have he : f.range = Hecke.ann (ray K s n) := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨a,rfl⟩; exact mem_ann_symbol hs hn hζ _
    have hk : f.ker = powers (SUnits K s) n := by
      refine Subgroup.ext fun a => ?_
      change heckeHom (symbol hζ a) = 1 ↔ ∃ b, b^n = a
      rw [map_eq_one_iff _ GalChar.injective_hecke, symbol_eq_one, unit_pow]
    rw [ha, ← index_ker, hk, index_units hs hζ]
  obtain ⟨a,ha⟩ : ψ ∈ f.range := he.symm ▸ mem_ann_ray hs ht hp
  exact ⟨symbol hζ a, (match_iff ..).mpr ha⟩

public theorem existence_kummer (hζ : IsPrimitiveRoot ζ n) (ψ : Hecke K) (hp : ψ^n = 1) :
    ∃ χ, Match χ ψ := by
  obtain ⟨r,hr,hk⟩ := exists_tail_le ψ.isOpen_ker
  obtain ⟨t,ht,hc⟩ := exists_clears K
  have hn : (atN n).Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset
      (fun _ h => Nat.le_of_dvd (Nat.pos_of_neZero n) h)
  obtain ⟨s,hs,hsub,hd⟩ := exists_detects hζ (ht.union (hr.union hn)) (hc.mono Set.subset_union_left)
  refine saturation hs (hc.mono (fun _ h => hsub (.inl h))) (fun _ h => hsub (.inr (.inr h)))
    hd hζ ψ hp ((tail_anti (places_mono (show r ⊆ s from fun _ h => hsub (.inr (.inl h))))).trans hk)

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Subgroup
open scoped Classical

/-! ### Extending through a cyclic quotient -/

section

variable {H G Q : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

-- Transport in the Group instance rather than costly defeq.
def ExtChars (A B : Type*) [Group A] [Group B] : Prop :=
  ∀ (f : B →* A) (g : B →* qbar), f.ker ≤ g.ker →
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x

lemma extends_comm {A B : Type*} [CommGroup A] [Finite A] [Group B] : ExtChars A B :=
  extends_char

lemma extends_char' {A B : Type*} [g : Group A] [hc : IsMulCommutative A] [Finite A] [Group B] :
    ExtChars A B := by
  let c : CommGroup A := { g with mul_comm := hc.is_comm.comm }
  exact (show c.toGroup = g from rfl) ▸ (show @ExtChars A B c.toGroup _ from extends_comm)

public lemma Char.extend_cyclic (i : H →* G) (q : G →* Q)
    (hi : Injective i) (ho : IsOpenMap i) (he : i.range = q.ker)
    (χ : Char H) (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x) :
    ∃ η : Char G, ∀ x, η (i x) = χ x := by
  -- Modulo ker χ, H is central; therefore the quotient of G is abelian.
  let N := χ.ker.map i
  have : N.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨y,hy,h⟩ := hv g x
    exact ⟨y,h.trans hx,hy⟩
  let r := QuotientGroup.mk' N
  let f := QuotientGroup.lift N q (he ▸ map_le_range _ _)
  have : IsMulCommutative (G ⧸ N) := by
    apply f.isMulCommutative_of_isCyclic_of_ker_le_center
    intro x hx

    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨x,rfl⟩ : z ∈ i.range := he.symm ▸ (show z ∈ q.ker from hx)
    rw [mem_center_iff]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y,hy,h⟩ := hv g x
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq_iff_div_mem.mpr ⟨y / x, ?_, ?_⟩
    · change χ (y / x) = 1
      rw [map_div, h, div_self (χ.ne_zero x)]
    · rw [map_div, hy]; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hN : IsOpen (N : Set G) := ho _ χ.isOpen_ker
  have : Finite (G ⧸ N) := by
    have := QuotientGroup.discreteTopology_iff.mpr hN
    exact finite_of_compact_of_discrete
  have hker : (r.comp i).ker ≤ χ.ker := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (QuotientGroup.eq_one_iff (i x)).mp hx
    exact hi h ▸ hy
  obtain ⟨η,hη⟩ := extends_char' (r.comp i) χ.toMonoidHom hker
  have : N ≤ (η.comp r).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show r x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  refine ⟨⟨η.comp r, Subgroup.isOpen_mono this hN⟩, fun x => ?_⟩
  change (η.comp r) (i x) = _
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (f := i)]
  exact hη x

end

/-! ### Descending the existence property -/

namespace Kummer

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  [Reciprocity]

lemma invariant (h : K ≤ L) [(GKrel K L).Normal] {χ : GalChar L} {ψ : Hecke K}
    (hm : Match χ (ψ.baseChange (inc h))) (g : GK K) (x : GK L) :
    ∃ y : GK L,
      inclusion (GK_antitone h) y = g * inclusion (GK_antitone h) x * g⁻¹ ∧ χ y = χ x := by
  let := incAlg h
  let e : L →+* L := restrictRel h g⁻¹
  have he : GalLift (g⁻¹ : GK K) e := GalLift.restrictRel h g⁻¹
  refine ⟨he.pull x, Subtype.ext ?_, ?_⟩
  · simp
  · have heq : e.comp (inc h) = inc h :=
      RingHom.ext fun _ => (restrictRel h g⁻¹).commutes _
    have hp := hm.pull he
    rw [← Hecke.baseChange_comp, heq] at hp
    exact DFunLike.congr_fun (hp.unique_left hm) x

lemma descend (hw : WeakExistence) (τ : GalChar K) (ψ : Hecke K)
    (hm : ∃ χ, Match χ (ψ.baseChange (inc τ.le_H))) : ∃ η, Match η ψ := by
  obtain ⟨χ,hm⟩ := hm
  let i := inclusion (GK_antitone τ.le_H)
  have ho : IsOpenMap i := (isOpen_GK τ.H).isOpenMap_inclusion (GK_antitone τ.le_H)
  have he : i.range = (restrictRel τ.le_H).ker := by
    rw [ker_restrictRel]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · exact fun g hg => ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨η,hη⟩ := χ.extend_cyclic i (restrictRel τ.le_H)
    (inclusion_injective _) ho he (invariant _ hm)
  change GalChar K at η
  have hη' : η.baseChange τ.le_H = χ := Char.ext hη
  have hd : (ψ / η.hecke).baseChange (inc τ.le_H) = 1 := by
    change Hecke.baseChangeHom (inc τ.le_H) (ψ / η.hecke) = 1
    rw [map_div, div_eq_one]
    change ψ.baseChange (inc τ.le_H) = η.hecke.baseChange (inc τ.le_H)
    rw [← η.hecke_baseChange, hη']
    exact hm.unique_right χ.match_hecke
  obtain ⟨δ,hδ⟩ := hw K τ (ψ / η.hecke) ((Hecke.baseChange_eq_one (inc τ.le_H) _).mp hd)
  exact ⟨δ*η, by simpa only [div_mul_cancel] using hδ.mul η.match_hecke⟩

variable {n : ℕ} [NeZero n]

omit [Reciprocity] in
lemma has_root (h : ∀ g ∈ GK K, modCyc n g = 1) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hz := isPrimitiveRoot_tateRoot n
  have hm : (tateRoot n : ℂ) ∈ K := by
    rw [← forall_GK_apply_eq_iff]
    intro g hg
    rw [modCyc_spec g hz.pow_eq_one, h g hg, ← map_one (modCyc n), ← modCyc_spec _ hz.pow_eq_one]
    rfl
  exact ⟨⟨_,hm⟩, IsPrimitiveRoot.of_map_of_injective hz (inclQbar K).injective⟩

lemma induction_aux (hw : WeakExistence) (ψ : Hecke K) (hp : ψ^n = 1) (s : Finset (ZMod n)ˣ)
    (hs : ∀ g ∈ GK K, modCyc n g ≠ 1 → modCyc n g ∈ s) :
    ∃ χ, Match χ ψ := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨ζ,hζ⟩ := has_root (K := K) (n := n)
      (fun g hg => by_contra fun h => Finset.notMem_empty _ (hs g hg h))
    exact existence_kummer hζ ψ hp
  | insert a s _ ih =>
    by_cases ha : a = 1
    · exact ih ψ hp fun g hg h => (Finset.mem_insert.mp (hs g hg h)).resolve_left (ha ▸ h)
    obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar ha
    let τ := Descent.cycChar K ((Units.coeHom _).comp φ)
    apply descend hw τ ψ
    apply ih
    · change (Hecke.baseChangeHom _ ψ)^n = 1
      rw [← map_pow, hp, map_one]
    intro g hg h
    have hg' := GK_antitone τ.le_H hg
    refine (Finset.mem_insert.mp (hs g hg' h)).resolve_left fun he => hφ (Units.ext ?_)
    rw [← he]
    change (⟨g,hg'⟩ : GK K) ∈ τ.ker
    rw [← τ.GKrel_H]
    exact hg

end Kummer

public lemma Existence.assemblyStep [Reciprocity] (hw : WeakExistence) : Existence where
  exists_match ψ :=
    have : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
    Kummer.induction_aux hw ψ (pow_orderOf_eq_one _) Finset.univ (fun _ _ _ => Finset.mem_univ _)

end OAI.NumberTheory.Transcendence.Arith.CFT
