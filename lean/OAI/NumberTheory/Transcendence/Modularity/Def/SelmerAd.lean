module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerPermutation
import OAI.NumberTheory.Transcendence.Modularity.MatrixCentralizer
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local Function
open Representation hiding Equiv
open Module (finrank)

variable {p : Nat.Primes} {G : Type} [Group G]

open CFT Filter

variable (ρ : Res p) (S Q : Finset Nat.Primes)

abbrev α := (proj ρ).rangeRestrict
def ad : Representation (ZMod p) (projG ρ) (M p) := (Ad p).comp (projG ρ).subtype
def ad0 : Representation (ZMod p) (projG ρ) (MatZero p) := (AdZero p).comp (projG ρ).subtype

lemma ad_apply (g) (x) : ad ρ (α ρ g) x = (ρ g).val * x * (ρ g)⁻¹.val := rfl
lemma trace_ad (g) (x) : (ad ρ g x).trace = x.trace := trace_Ad _ _ _

/-- Configurations we will work with. -/
structure Ready : Prop where
  good : ρ.Good
  cover : Cover S (α ρ)
  tests (q) : q ∈ Q → Test ρ (FrobQ q)
  windows (H : Subgroup (projG ρ)) : Admissible p H →
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E) (W : Window p E),
      GK E = H.comap (α ρ) ∧ W.S = S ∧ W.Q = Q ∧ W.Optimal

variable {ρ S Q}

lemma cover_ad (hρ : ρ.Good) (h : ∀ s ∉ S, (ρ.loc s).Unram) : Cover S (α ρ) where
  surj := (proj ρ).rangeRestrict_surjective
  lc := by
    intro s
    rw [← Set.preimage_image_eq s Subtype.val_injective]
    exact ((IsLocallyConstant.iff_continuous _).mpr hρ.continuous)
      {x | Matrix.ProjGenLinGroup.mk x ∈ Subtype.val '' s}
  unram s hs g hg := Subtype.ext (by
    change Matrix.ProjGenLinGroup.mk (ρ.loc s g) = 1
    rw [h s hs g hg, map_one])

lemma enforce_ready (sieve : Sieve) (hρ : ρ.Good) (hp : p ∈ S) (hu : ∀ s ∉ S, (ρ.loc s).Unram) :
    ∀ᶠ Q in Enforce ρ, Ready ρ S Q := by
  have C := cover_ad hρ hu
  refine (enforce_test ρ).mp ?_
  refine Eventually.mono ?_ fun Q h t => ⟨hρ,C,t,h⟩
  rw [eventually_all]
  intro H
  rw [eventually_all]
  intro h
  obtain ⟨E,hE,he⟩ := exists_GK_eq (H.comap (α ρ)) (C.lc H)
  filter_upwards [enforce_optimal ((sieve p ρ hρ).2 H h E he) hp]
  rintro Q ⟨W,hW⟩
  exact ⟨E,hE,W,he,hW⟩

lemma Cover.quotient_atlas {α : GQ →* G} (C : Cover S α) {E : IntermediateField ℚ ℂ}
    {H : Subgroup G} (he : GK E = H.comap α) : Atlas α E (↑(1 : G) : G ⧸ H) where
  reach x := by
    obtain ⟨g,rfl⟩ := (QuotientGroup.mk_surjective.comp C.surj) x
    exact ⟨g, congrArg _ (mul_one (α g))⟩
  stabilizer g := by
    rw [he]
    change (↑(α g * 1) : G ⧸ H) = _ ↔ α g ∈ H
    rw [QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]

namespace Ready

variable (R : Ready ρ S Q)
include R

lemma regular_window :
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E) (W : Window p E),
      Atlas (α ρ) E (1 : projG ρ) ∧ W.S = S ∧ W.Q = Q ∧ W.Optimal := by
  obtain ⟨E,hE,W,he,hW⟩ := R.windows ⊥ (.inr (by simp [p.prop.ne_one]))
  refine ⟨E,hE,W,⟨?_, ?_⟩,hW⟩
  · intro x
    simp only [smul_eq_mul, mul_one]
    exact R.cover.surj x
  · intro g
    rw [he, smul_eq_mul, mul_one]
    rfl

variable [Reciprocity] [Existence]

lemma finite_reg : Finite (F S Q (α ρ) (perm (ZMod p) (projG ρ) (projG ρ))) := by
  obtain ⟨_,_,W,A,rfl,rfl,hW⟩ := R.regular_window
  exact (W.permutation hW R.cover A).1

lemma finite {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (μ : Representation (ZMod p) (projG ρ) U) :
    Finite (F S Q (α ρ) μ) :=
  have := R.finite_reg
  finite_F ..

lemma vanishesOnPerm : VanishesOnPerm p (projG ρ) (score p S Q (α ρ)) := by
  intro H hH
  obtain ⟨_,_,W,he,rfl,rfl,hW⟩ := R.windows H hH
  exact (W.permutation hW R.cover (R.cover.quotient_atlas he)).2

lemma interpolate (I : Interpolate) :
    (p.val = 2 → score p S Q (α ρ) (ad ρ) = 0) ∧
    (p.val ≠ 2 → score p S Q (α ρ) (ad0 ρ) = 0) := by
  have := R.finite_reg
  refine I p R.good.small (projG ρ) _ (score_valuation ..) ?_ R.vanishesOnPerm _
    (projG ρ).subtype_injective
  intro hp
  refine score_subadditive _ _ _ _ (by omega) ?_
  exact fun q hq h => (R.tests q hq).ord (by omega) (h.trans (orderOf_dvd_of_pow_eq_one
    (Subtype.ext (by
      change Matrix.ProjGenLinGroup.mk (ρ _) ^ _ = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]))))

end Ready

open Matrix

def regular (ρ : Res p) (g : GQ) : Prop := ¬ ∃ c : ZMod p, (ρ g).val = c • 1

lemma regular_conjQ (hρ : ρ.Good) : regular ρ conjQ := by
  rintro ⟨c,hc⟩
  have h : (ρ conjQ).val * (ρ conjQ).val = 1 := by
    rw [← Units.val_mul, ← map_mul, conjQ_mul_self, map_one]
    rfl
  rw [hc, smul_mul_assoc, one_mul, smul_smul, ← sq] at h
  have h' : (ρ conjQ).val.det = -1 := by
    change (ρ.det conjQ).val = _
    rw [hρ.det_cyc, cycMod_conjQ]
    rfl
  rw [hc, det_smul, det_one, mul_one, Fintype.card_fin] at h'
  have hsq : c^2 = 1 := by simpa using congrFun (congrFun h 0) 0
  have : c = 1 := (sq_eq_one_iff.mp hsq).elim id (fun he => he.trans (h'.symm.trans hsq))
  rw [this, one_smul] at hc
  exact hρ.conj_ne_one (Units.ext hc)

lemma h0_regular {g} (h : regular ρ g) :
    h0 (cycIncl (α ρ g)) (ad ρ) = 2 := by
  have he : fixed (cycIncl (α ρ g)) (ad ρ) =
      Submodule.span (ZMod p) (Set.range ![1, (ρ g).val]) := by
    ext x
    rw [fixed_cyc, ad_apply, Units.mul_inv_eq_iff_eq_mul, range_cons_cons_empty,
      Submodule.mem_span_pair]
    refine (CH.matrix_commute_iff h).trans ?_
    exact exists_congr fun _ => exists_congr fun _ => eq_comm
  rw [h0, he, finrank_span_eq_card, Fintype.card_fin]
  exact (LinearIndependent.pair_iff' one_ne_zero).mpr fun a ha => h ⟨a, ha.symm⟩

lemma ad_one (ρ : Res p) (g) : ad ρ g 1 = 1 := by
  obtain ⟨g,rfl⟩ := (proj ρ).rangeRestrict_surjective g
  rw [ad_apply, mul_one]
  exact Units.mul_inv _

lemma h0_ad (hρ : ρ.Good) : h0 (MonoidHom.id _) (ad ρ) = 1 := by
  have he : fixed (MonoidHom.id _) (ad ρ) = (ZMod p) ∙ (1 : M p) := by
    refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr (ad_one ρ))
    obtain ⟨a,rfl⟩ := hρ.absIrr.schur x (fun g =>
      ((Units.mul_inv_eq_iff_eq_mul _).mp (hx (α ρ g))).symm)
    exact Submodule.mem_span_singleton.mpr ⟨a,(Algebra.algebraMap_eq_smul_one a).symm⟩
  rw [h0, he]
  exact finrank_span_singleton one_ne_zero

lemma dim_ad (p : Nat.Primes) : finrank (ZMod p) (M p) = 4 := by
  simp [M, Module.finrank_matrix]

lemma dim_ad0 (p : Nat.Primes) : finrank (ZMod p) (MatZero p) = 3 := by
  have h := (traceLinearMap (Fin 2) (ZMod p) (ZMod p)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr trace_surjective, finrank_top, Module.finrank_self, dim_ad] at h
  exact Nat.add_left_cancel h

def subAd (ρ : Res p) : (ad0 ρ).IntertwiningMap (ad ρ) where
  toLinearMap := (matZero p).subtype
  isIntertwining' _ := rfl

lemma trace_one_ne_zero (hp : p.val ≠ 2) : (1 : M p).trace ≠ 0 := by
  rw [trace_one, Fintype.card_fin]
  exact (CharP.cast_eq_zero_iff (ZMod p) p.val 2).not.mpr
    ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).not.mpr hp)

lemma h0_regular0 {g} (h : regular ρ g) (hp : p.val ≠ 2) :
    h0 (cycIncl (α ρ g)) (ad0 ρ) = 1 := by
  let i := cycIncl (α ρ g)
  have he := dim_exact (fixedMap i (subAd ρ)) ((traceLinearMap ..).comp
    (fixed i (ad ρ)).subtype) (by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')) (by
      intro x
      constructor
      · intro hx
        exact ⟨⟨⟨x.val,hx⟩, fun t => Subtype.ext (x.prop t)⟩, rfl⟩
      · rintro ⟨y,rfl⟩; exact y.val.prop) (by
      intro a
      refine ⟨(a/(1 : M p).trace) • ⟨1,fun _ => ad_one _ _⟩, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ (trace_one_ne_zero hp))
  rw [Module.finrank_self, ← h0.eq_def, h0_regular h] at he
  exact Nat.add_right_cancel he.symm

namespace Ready

variable (R : Ready ρ S Q)
include R

lemma frob_sum {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (μ : Representation (ZMod p) (projG ρ) U) (d : ℕ)
    (hd : ∀ g, regular ρ g → h0 (cycIncl (α ρ g)) μ = d) :
    ∑ q ∈ Q, (h0 (cycIncl (α ρ (FrobQ q))) μ : ℤ) = Q.card * (d : ℤ) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun q hq => by rw [hd _ (R.tests q hq).nonscalar])

variable [Reciprocity] [Existence]

lemma dim_two (I : Interpolate) (hp : p.val = 2) :
    dimF S Q (α ρ) (ad ρ) = 2 * Q.card + 3 := by
  have h := (R.interpolate I).1 hp
  simp only [score, ite_eq_left hp, dim_ad, h0_ad R.good, h0_regular (regular_conjQ R.good),
    R.frob_sum _ _ (fun _ => h0_regular)] at h
  omega

lemma dim_odd (I : Interpolate) (hp : p.val ≠ 2) :
    dimF S Q (α ρ) (ad0 ρ) = Q.card + 2 := by
  have h := (R.interpolate I).2 hp
  simp only [score, ite_eq_right hp, dim_ad0, h0_regular0 (regular_conjQ R.good) hp,
    R.frob_sum _ _ (fun _ h => h0_regular0 h hp)] at h
  omega

end Ready

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
