module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Elimination
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.UnitCriterion
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Proof of isometry and residues

Both assertions when the ambient valued field is algebraically closed
are immediate applications of elimination. Descend using extensions
of duals (for isometry) and additive maps between the residue targets
(for residues).
-/

namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog

variable {K : Type} [Field K]

/-- Membership in a finitely generated lattice is detected on duals. -/
lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    -- Project away from x j. The coefficient subtracted is always integral.
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)

open OAI.NumberTheory.Transcendence

variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

local notation "pull" => KaehlerDifferential.map k k K L
local notation "down " P : max => ValuationSubring.comap P (algebraMap K L)
local notation : max "lift " P : max => RZ.valuationMap (B := P) (algebraMap K L) le_rfl

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → down P) (x : ι → K) :
    pull (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, lift P (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L (lift P _)]
  rfl

lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]

variable [CharZero k]

lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h

omit [CharZero k] in
lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x

lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : pull ω ∈ Submodule.span P (Set.range (pull ∘ x))) :
    ω ∈ Submodule.span (down P) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g (pull z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)

lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k (down P))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span (down P) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : pull ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range (pull ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap pull
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩

open IsLocalRing

lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)

lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this

variable {κ : Type} [Field κ]

open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap (down P) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))

lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ down P)
    (red : (down P) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap (down P) ord)
    {ι : Type} (s : Finset ι) (a : ι → down P) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField (down P)) hn
  let g := ResidueField.map (lift P)
  have hfg b z : g (f (red b * z)) = residue P (lift P b) * g (f z) := by
    have e : red b * z = residue (down P) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => lift P (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr

end Dlog

/-- Isometry and residue lemmas, for use in the proof of Theorem A. -/
public theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h

end OAI.NumberTheory.Vojta.Geometry
