module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveInterpolate
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.GroupTheory.Sylow
import OAI.NumberTheory.Transcendence.Modularity.Def.LocalUpper

/-!
# From subadditivity to additivity

For modular representations of a finite group suppose we have an isomorphism
invariant d additive on direct sums, subadditive on short exact sequences,
vanishing on permutation modules. Then d is actually *additive* on short
exact sequences (`SESUpgrade`). Consider M ↦ T(M) := M^(G/P) where P is
a Sylow p-subgroup; M splits off, leaving the reduced power (kernel of
augmentation). We show d(T(M)) = 0 via coinduction and existence of
fixed points for p-group actions. Thus d of the reduced power equals
−d(M), making this subadditive too.

Reusing `Def.Local` including the powers and unipotent-quotient lemma.

Also develops some lemmas for working with permutation modules.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Representation

attribute [local instance] factInterp

variable {p : Nat.Primes} {G : Type} [Group G]
local notation "k" => ZMod p

variable {d : ValuationOnReps p G}

@[expose] public section
namespace IsValuationOnReps
open MulAction

lemma trivial_space (hd : IsValuationOnReps p G d) {V : Type} [AddCommGroup V]
    [Module k V] [Subsingleton V] (μ : Representation k G V) :
    d μ = 0 := by
  have h : d (μ.prod μ) = d μ :=
    hd.iso (.mk (.ofSubsingleton ..) fun g => LinearMap.ext fun _ => Subsingleton.elim ..)
  rw [hd.prod] at h
  omega

/-- If d vanishes on the individual orbits it vanishes on the whole permutation module. -/
lemma perm_zero [Finite G] (hd : IsValuationOnReps p G d)
    (X : Type) [MulAction G X] [Finite X]
    (h : ∀ x : X, d (perm k G (G ⧸ stabilizer G x)) = 0) :
    d (perm k G X) = 0 := by
  classical
  induction n : Nat.card X using Nat.strong_induction_on generalizing X with
  | h m ih =>
    cases isEmpty_or_nonempty X
    · exact hd.trivial_space _
    rename_i hX
    let x : X := hX.some
    let Y : SubMulAction G X := ⟨(orbit G x)ᶜ, by
      rintro g y hy ⟨a, ha⟩
      exact hy ⟨g⁻¹ * a, by dsimp only at ha ⊢; rw [mul_smul, ha, inv_smul_smul]⟩⟩
    let Z := G ⧸ stabilizer G x
    let e : (Z ⊕ Y) ≃ X :=
      (_root_.Equiv.sumCongr (orbitEquivQuotientStabilizer G x).symm (.refl Y)).trans
        (_root_.Equiv.Set.sumCompl _)
    let E : (perm k G X).Equiv ((perm k G Z).prod (perm k G Y)) :=
      .mk ((LinearEquiv.funCongrLeft k k e).trans (.sumArrowLequivProdArrow ..))
        (fun g => LinearMap.ext fun f => Prod.ext (funext fun a =>
          QuotientGroup.induction_on a fun a =>
            congrArg f (mul_smul g⁻¹ a x).symm) rfl)
    rw [hd.iso E, hd.prod, h x, zero_add]
    have hn : Nat.card Y < m := by
      rw [← n, ← Nat.card_congr e, Nat.card_sum]
      exact Nat.lt_add_of_pos_left Nat.card_pos
    refine ih _ hn Y (fun y => ?_) rfl
    rw [show stabilizer G y = stabilizer G y.val from
      Subgroup.ext fun _ => Subtype.ext_iff]
    exact h y.val

end IsValuationOnReps
end

variable {L M N : Type}
  [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module (ZMod p) L] [Module (ZMod p) M] [Module (ZMod p) N]
  {ℓ : Representation (ZMod p) G L} {μ : Representation (ZMod p) G M} {ν : Representation (ZMod p) G N}
  {X : Type} [MulAction G X]

@[expose] public section
namespace perm

variable [Fintype X] (μ) (v : X → M) (hv : ∀ (g : G) (x : X), v (g • x) = μ g (v x))

/-- Map out of the permutation module specified by equivariant vectors. -/
def lift (hv : ∀ (g : G) (x : X), v (g • x) = μ g (v x)) :
    (perm k G X).IntertwiningMap μ where
  toLinearMap := Fintype.linearCombination k v
  isIntertwining' g := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, ← hv]
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun x => by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul]).symm

lemma lift_apply (f : X → k) : lift μ v hv f = ∑ x, f x • v x := rfl

lemma lift_single [DecidableEq X] (x : X) : lift μ v hv (Pi.single x 1) = v x := by
  simp [lift_apply, Pi.single_apply]

end perm
end

namespace SESUpgrade

open Function LocalEP

section Coind

variable {P : Subgroup G}

open CategoryTheory in
lemma coindMap_surjective [Finite G] {μ : Representation k P M} {ν : Representation k P N}
    (f : μ.IntertwiningMap ν) (hf : Surjective f) :
    Surjective (coindMap P.subtype f) := by
  let a : Rep.of μ ⟶ Rep.of ν := Rep.ofHom f
  have : Epi a := (Rep.epi_iff_surjective _).mpr hf
  exact (Rep.epi_iff_surjective ((Rep.coindFunctor k P.subtype).map a)).mp inferInstance

/-- The power indexed by cosets is coinduced. -/
def asCoind (μ : Representation k G M) (P : Subgroup G) :
    (permute μ (G ⧸ P)).Equiv (coind P.subtype (rest μ P)) where
  toFun f := ⟨fun g => μ g (f ↑g⁻¹), fun s g => by
    change μ (s.val * g) (f ↑(s.val * g)⁻¹) = μ s.val (μ g _)
    rw [map_mul, Module.End.mul_apply, mul_inv_rev,
      QuotientGroup.eq.mpr (show (g⁻¹ * s.val⁻¹)⁻¹ * g⁻¹ ∈ P by simp)]⟩
  map_add' := fun _ _ => Subtype.ext (funext fun g => map_add (μ g) ..)
  map_smul' := fun _ _ => Subtype.ext (funext fun g => map_smul (μ g) ..)
  invFun b := Quotient.lift (fun g => μ g (b.val g⁻¹)) (by
    intro g h he
    have e := b.prop ⟨_, QuotientGroup.leftRel_apply.mp he⟩ h⁻¹
    change b.val (g⁻¹ * h * h⁻¹) = μ (g⁻¹ * h) _ at e
    rw [mul_inv_cancel_right] at e
    rw [e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])
  left_inv f := funext fun x => QuotientGroup.induction_on x fun g => by
    change μ g (μ g⁻¹ (f ↑g⁻¹⁻¹)) = _
    simp [← Module.End.mul_apply, ← map_mul]
  right_inv b := Subtype.ext (funext fun g => by
    change μ g (μ g⁻¹ (b.val g⁻¹⁻¹)) = _
    simp [← Module.End.mul_apply, ← map_mul])
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext (funext fun h => by
    change μ h (μ g (f ↑(g⁻¹ * h⁻¹))) = μ (h * g) (f ↑(h * g)⁻¹)
    rw [mul_inv_rev, map_mul, Module.End.mul_apply])

lemma coind_subadd [Finite M] [Finite N] [Finite G]
    (hs : SESLaw p G d (· ≤ ·)) {μ : Representation k P M} {ν : Representation k P N}
    (π : μ.IntertwiningMap ν) (hπ : Surjective π) :
    d (coind P.subtype μ) ≤ d (coind P.subtype (kerR π)) + d (coind P.subtype ν) := by
  refine hs (coindMap P.subtype (kerIn π)) _ ?_ ?_ (coindMap_surjective π hπ)
  · intro x y h
    exact Subtype.ext (funext fun g =>
      Subtype.ext (congrFun (congrArg Subtype.val h) g))
  · intro x; constructor
    · intro hx
      exact ⟨⟨fun g => ⟨x.val g, congrFun (congrArg Subtype.val hx) g⟩,
        fun s g => Subtype.ext (x.prop s g)⟩, rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (funext fun g => (y.val g).prop)

lemma coind_le [Finite M] [Finite G] (hp : IsPGroup p P)
    (hd : IsValuationOnReps p G d) (hs : SESLaw p G d (· ≤ ·))
    (hp0 : d (perm k G (G ⧸ P)) = 0)
    (μ : Representation k P M) :
    d (coind P.subtype μ) ≤ 0 := by
  induction n : Nat.card M using Nat.strong_induction_on generalizing M with
  | h m ih =>
    cases subsingleton_or_nontrivial M
    · exact (hd.trivial_space _).le
    obtain ⟨π,hπ⟩ := unipotent_quot (μ := μ) (hp.to_quotient ⊥) bot_le
    refine (coind_subadd hs π hπ).trans
      (add_nonpos (ih _ ?_ (kerR π) rfl) ?_)
    · rw [← n]
      obtain ⟨x,hx⟩ := hπ 1
      exact Finite.card_subtype_lt (x := x) (fun he => one_ne_zero (hx.symm.trans he))
    · exact ((hd.iso (asCoind (trivial k G k) P)).symm.trans hp0).le

/-- Vanishing of d on the power indexed by cosets. The
opposite inequality to `coind_le` follows using a permutation cover of μ. -/
lemma permute_zero [Finite M] [Finite G] (hp : IsPGroup p P)
    (hd : IsValuationOnReps p G d) (hs : SESLaw p G d (· ≤ ·))
    (h0 : ∀ H : Subgroup G, d (perm k G (G ⧸ H)) = 0)
    (μ : Representation k G M) :
    d (permute μ (G ⧸ P)) = 0 := by
  rw [hd.iso (asCoind μ P)]
  refine le_antisymm (coind_le hp hd hs (h0 P) _) ?_
  classical
  let := Fintype.ofFinite M
  let := MulAction.compHom M μ
  let π := perm.lift μ id (fun _ _ => rfl)
  let f : IntertwiningMap (rest (perm k G M) P) (rest μ P) :=
    ⟨π.toLinearMap, fun s => π.isIntertwining' s.val⟩
  have e := coind_subadd hs f (fun m => ⟨_, perm.lift_single μ id (fun _ _ => rfl) m⟩)
  let e' : (perm k G ((G ⧸ P) × M)).Equiv (permute (perm k G M) (G ⧸ P)) :=
    .mk (.curry ..) fun _ => rfl
  rw [← hd.iso (e'.trans (asCoind _ P)), hd.perm_zero _ fun _ => h0 _] at e
  exact e.trans (add_le_of_nonpos_left (coind_le hp hd hs (h0 P) _))

end Coind

section Reduced

variable (X) [Fintype X]

abbrev red (μ : Representation k G M) := kerR (aug μ X)

def redSplit (hX : (Fintype.card X : k) ≠ 0) (μ : Representation k G M) :
    ((red X μ).prod μ).Equiv (permute μ X) := by
  let s := (Fintype.card X : k)⁻¹ • diag μ X
  have hs : (aug μ X).toLinearMap ∘ₗ s.toLinearMap = LinearMap.id := LinearMap.ext fun m => by
    change (∑ _ : X, (Fintype.card X : k)⁻¹ • m) = m
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_inv_smul₀ hX]
  have he : Exact (kerIn (aug μ X)).toLinearMap (aug μ X).toLinearMap :=
    LinearMap.exact_subtype_ker_map _
  refine .mk (he.splitSurjectiveEquiv Subtype.val_injective ⟨s.toLinearMap,hs⟩).val.symm
    fun g => LinearMap.ext fun ⟨x,m⟩ => ?_
  change permute μ X g x.val + s (μ g m) = permute μ X g (x.val + s m)
  rw [map_add, s.isIntertwining]

def redMap (i : ℓ.IntertwiningMap μ) : (red X ℓ).IntertwiningMap (red X μ) where
  toFun f := ⟨fun x => i (f.val x), by
    change ∑ x, i (f.val x) = 0
    rw [← map_sum, show ∑ x, f.val x = 0 from f.prop, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun x => map_add i ..)
  map_smul' _ _ := Subtype.ext (funext fun x => map_smul i ..)
  isIntertwining' g := LinearMap.ext fun _ => Subtype.ext (funext fun _ => i.isIntertwining _ _ g _)

lemma red_le [Finite L] [Finite M] [Finite N] (hs : SESLaw p G d (· ≤ ·))
    (i : ℓ.IntertwiningMap μ) (π : μ.IntertwiningMap ν)
    (hi : Injective i) (e : Exact i π) (hp : Surjective π) :
    d (red X μ) ≤ d (red X ℓ) + d (red X ν) := by
  refine hs (redMap X i) (redMap X π) ?_ ?_ ?_
  · intro a b h
    exact Subtype.ext (funext fun x => hi (congrFun (congrArg Subtype.val h) x))
  · intro b; constructor
    · intro hb
      choose a ha using fun x => (e (b.val x)).mp (congrFun (congrArg Subtype.val hb) x)
      have : ∑ x, a x = 0 := hi (by simp only [map_sum, ha, map_zero]; exact b.prop)
      exact ⟨⟨a,this⟩,Subtype.ext (funext ha)⟩
    · rintro ⟨a,rfl⟩
      exact Subtype.ext (funext fun x => (e _).mpr ⟨a.val x,rfl⟩)
  · obtain ⟨s, hs'⟩ := π.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hp)
    intro c
    have : ∑ x, s (c.val x) = 0 := by
      rw [← map_sum, show ∑ x, c.val x = 0 from c.prop, map_zero]
    exact ⟨⟨fun x => s (c.val x),this⟩,
      Subtype.ext (funext fun x => DFunLike.congr_fun hs' (c.val x))⟩

end Reduced

lemma red_neg [Finite M] [Finite G] (P : Sylow p G)
    [Fintype (G ⧸ (P : Subgroup G))]
    (hd : IsValuationOnReps p G d) (hs : SESLaw p G d (· ≤ ·))
    (h0 : ∀ H : Subgroup G, d (perm k G (G ⧸ H)) = 0)
    (μ : Representation k G M) :
    d (red (G ⧸ (P : Subgroup G)) μ) = -d μ := by
  have hc : (Fintype.card (G ⧸ (P : Subgroup G)) : k) ≠ 0 := by
    rw [Ne, Fintype.card_eq_nat_card, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  rw [eq_neg_iff_add_eq_zero, ← hd.prod, hd.iso (redSplit _ hc μ)]
  exact permute_zero P.isPGroup' hd hs h0 μ

public theorem assemblyStep : SESUpgrade := by
  intro p G _ _ d hd hs h0 L M N _ _ _ _ _ _ _ _ _ ℓ μ ν i π hi e hp
  refine le_antisymm (hs i π hi e hp) ?_
  let P := Classical.arbitrary (Sylow p G)
  let := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  have h := red_le (G ⧸ (P : Subgroup G)) hs i π hi e hp
  rw [red_neg P hd hs h0, red_neg P hd hs h0, red_neg P hd hs h0,
      ← neg_add, neg_le_neg_iff] at h
  exact h

end SESUpgrade
end OAI.NumberTheory.Transcendence.Modularity.Def
