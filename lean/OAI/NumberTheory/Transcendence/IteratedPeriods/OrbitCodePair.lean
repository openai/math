module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitSeparation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonReturnPackets
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Congruence classes of an orbit lattice

A linear functional with high valuation on an orbit cuts out an invariant
lattice. Two congruence classes on this lattice control a small row and a
factorization with unit pairing.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

@[expose] public section

def HasSmallRowCongruence (C M r : ℕ) (P : Matrix I I ℤ_[2]) (q : I → ℤ_[2]) (h : GL I ℤ_[2]) : Prop :=
  ∀ b k : ℕ, M*r ≤ b → b ≤ k → k+r ≤ b+C*r →
    ∃ x : I → ℤ, (∀ i, 2 ^ r * (x i).natAbs ≤ 2 ^ b) ∧
      PadicInt.toZModPow (k+r) ∘ ((Int.cast ∘ x) ᵥ* (h.val * P)) =
        PadicInt.toZModPow (k+r) ∘ ((2 ^ k : ℤ_[2]) • q)

def HasUnitFactorization (v : I → ℤ_[2]) (P : Matrix I I ℤ_[2]) (q : I → ℤ_[2]) (h : GL I ℤ_[2]) : Prop :=
  ∃ u, (h.val * P) *ᵥ u = v ∧ IsUnit (q ⬝ᵥ u)

variable (I) in
structure OrbitCodePair (r : ℕ) where
  P : Matrix I I ℤ_[2]
  q : I → ℤ_[2]
  g : GL I ℤ_[2]
  f : GL I ℤ_[2] → I → ZMod (2 ^ r)

instance (r : ℕ) : Inhabited (OrbitCodePair I r) := ⟨⟨0, 0, 1, 0⟩⟩

structure OrbitCodePair.IsValid (C M : ℕ) {r : ℕ} (V : OrbitCodePair I r)
    (Γ : Subgroup (GL I ℤ_[2])) (v : I → ℤ_[2]) : Prop where
  code : FiniteActionCode Γ V.f ((2 ^ r : ℝ) ^ Fintype.card I)
  target : V.g ∈ Γ
  smallRow : ∀ h ∈ Γ, V.f h = V.f 1 → HasSmallRowCongruence C M r V.P V.q h
  unitFactorization : ∀ h ∈ Γ, V.f h = V.f V.g → HasUnitFactorization v V.P V.q h

end

-- A square generator matrix of the lattice over the principal ideal ring.
open Module in
lemma exists_matrix_range_eq {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (L : Submodule R (I → R)) :
    ∃ P : Matrix I I R, P.mulVecLin.range = L := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank R L)) ≤ Fintype.card I by simpa using L.finrank_le)
  have : Free R L := free_of_finite_type_torsion_free'
  let e := (finBasis R L).equivFun.symm
  let g := e.toLinearMap ∘ₗ LinearMap.funLeft R R i
  have hg : Function.Surjective g := e.surjective.comp i.injective.surjective_comp_right
  refine ⟨LinearMap.toMatrix' (L.subtype ∘ₗ g), ?_⟩
  change LinearMap.range (toLin' _) = _
  rw [toLin'_toMatrix', LinearMap.range_comp, LinearMap.range_eq_top.mpr hg]
  simp

variable {Γ : Subgroup (GL I ℤ_[2])} {p v : I → ℤ_[2]} {t r : ℕ}

def annihilatorLattice (Γ : Subgroup (GL I ℤ_[2])) (p : I → ℤ_[2]) (t : ℕ) :
    Submodule ℤ_[2] (I → ℤ_[2]) where
  carrier := {z | ∀ h ∈ Γ, 2 ^ t ∣ p ⬝ᵥ h.val *ᵥ z}
  zero_mem' := fun _ _ => by simp
  add_mem' hx hy h hh := by rw [mulVec_add, dotProduct_add]; exact dvd_add (hx h hh) (hy h hh)
  smul_mem' c _ hx h hh := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact dvd_mul_of_dvd_right (hx h hh) _

lemma mulVec_mem_annihilatorLattice {g} (hg : g ∈ Γ) {z} (hz : z ∈ annihilatorLattice Γ p t) :
    g.val *ᵥ z ∈ annihilatorLattice Γ p t := by
  intro h hh
  rw [mulVec_mulVec, ← Units.val_mul]
  exact hz _ (Γ.mul_mem hh hg)

variable {P : Matrix I I ℤ_[2]} {q : GL I ℤ_[2] → I → ℤ_[2]}

/-- Generator matrix with a divided linear functional on each translate. -/
structure OrbitLatticePresentation (Γ : Subgroup (GL I ℤ_[2])) (p : I → ℤ_[2]) (t : ℕ)
    (P : Matrix I I ℤ_[2]) (q : GL I ℤ_[2] → I → ℤ_[2]) : Prop where
  gen : P.mulVecLin.range = annihilatorLattice Γ p t
  probe : ∀ h ∈ Γ, p ᵥ* (h⁻¹.val * P) = (2 ^ t : ℤ_[2]) • q h

lemma exists_orbitLatticePresentation (Γ : Subgroup (GL I ℤ_[2])) (p : I → ℤ_[2]) (t : ℕ) :
    ∃ P q, OrbitLatticePresentation Γ p t P q := by
  obtain ⟨P, hP⟩ := exists_matrix_range_eq (annihilatorLattice Γ p t)
  have hu u : P *ᵥ u ∈ annihilatorLattice Γ p t := hP ▸ (show _ ∈ P.mulVecLin.range from ⟨u, rfl⟩)
  have hd : ∀ h ∈ Γ, ∀ i, 2 ^ t ∣ (p ᵥ* (h⁻¹.val * P)) i := by
    intro h hh i
    rw [← dotProduct_single_one (p ᵥ* _) i, ← dotProduct_mulVec, ← mulVec_mulVec]
    exact hu _ _ (Γ.inv_mem hh)
  choose! q hq using hd
  exact ⟨P, q, hP, fun h hh => funext (hq h hh)⟩

def reductionCode (r : ℕ) (q : GL I ℤ_[2] → I → ℤ_[2]) (h : GL I ℤ_[2]) : I → ZMod (2 ^ r) :=
  PadicInt.toZModPow r ∘ q h

lemma reduce_mul_pow_eq_iff (k r : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow (k+r) (2 ^ k * x) = PadicInt.toZModPow (k+r) (2 ^ k * y) ↔
      PadicInt.toZModPow r x = PadicInt.toZModPow r y := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff, ← mul_sub]
  conv_rhs => rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff]
  rw [pow_add, mul_dvd_mul_iff_left (by simp)]

namespace OrbitLatticePresentation

variable (S : OrbitLatticePresentation Γ p t P q) {a b : GL I ℤ_[2]}
include S

lemma dotProduct_mulVec_eq (ha : a ∈ Γ) u :
    p ⬝ᵥ a⁻¹.val *ᵥ P *ᵥ u = 2 ^ t * (q a ⬝ᵥ u) := by
  rw [mulVec_mulVec, dotProduct_mulVec, S.probe _ ha, smul_dotProduct, smul_eq_mul]

lemma reductionCode_eq_iff (ha : a ∈ Γ) (hb : b ∈ Γ) :
    let F := PadicInt.toZModPow (p := 2) (t+r)
    reductionCode r q a = reductionCode r q b ↔
      ∀ z ∈ annihilatorLattice Γ p t, F (p ⬝ᵥ a⁻¹.val *ᵥ z) = F (p ⬝ᵥ b⁻¹.val *ᵥ z) := by
  rw [← S.gen]
  dsimp only
  constructor
  · rintro e _ ⟨u, rfl⟩
    rw [mulVecLin_apply, S.dotProduct_mulVec_eq ha, S.dotProduct_mulVec_eq hb, reduce_mul_pow_eq_iff,
      RingHom.map_dotProduct, RingHom.map_dotProduct]
    rw [show PadicInt.toZModPow r ∘ q a = _ from e]
    rfl
  · intro h
    ext i : 1
    have e := h _ (LinearMap.mem_range_self P.mulVecLin (Pi.single i 1))
    rw [mulVecLin_apply, S.dotProduct_mulVec_eq ha, S.dotProduct_mulVec_eq hb, reduce_mul_pow_eq_iff,
      dotProduct_single_one, dotProduct_single_one] at e
    exact e

lemma finiteActionCode : FiniteActionCode Γ (reductionCode r q) ((2 ^ r : ℝ) ^ Fintype.card I) where
  finite := Set.toFinite _
  card := by
    have hc := Set.ncard_le_card (reductionCode r q '' (Γ : Set (GL I ℤ_[2])))
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc
  stable := by
    intro a ha b hb e g hg
    refine (S.reductionCode_eq_iff (Γ.mul_mem hg ha) (Γ.mul_mem hg hb)).mpr fun z hz => ?_
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul,
      ← mulVec_mulVec, ← mulVec_mulVec]
    exact (S.reductionCode_eq_iff ha hb).mp e _ (mulVec_mem_annihilatorLattice (Γ.inv_mem hg) hz)
  level := by
    refine ⟨t+r, fun a ha b hb e => ?_⟩
    refine (S.reductionCode_eq_iff ha hb).mpr fun z _ => ?_
    let F := PadicInt.toZModPow (p := 2) (t+r)
    have he : a⁻¹.val.map F = b⁻¹.val.map F := by
      have ee : FiniteLevelTransport.reduce FiniteLevelTransport.two (t+r) a⁻¹ = FiniteLevelTransport.reduce FiniteLevelTransport.two (t+r) b⁻¹ := by
        rw [map_inv, map_inv, e]
      exact congrArg Units.val ee
    rw [RingHom.map_dotProduct, RingHom.map_dotProduct]
    have ee : F ∘ (a⁻¹.val *ᵥ z) = F ∘ (b⁻¹.val *ᵥ z) := by
      ext i : 1
      rw [Function.comp_apply, Function.comp_apply, RingHom.map_mulVec, RingHom.map_mulVec, he]
    rw [ee]

lemma unitFactorization {g : GL I ℤ_[2]} (hg : g ∈ Γ) (hv : v ∈ annihilatorLattice Γ p t)
    (hit : ¬2 ^ (t+1) ∣ p ⬝ᵥ g⁻¹.val *ᵥ v)
    (hr : 1 ≤ r)
    (ha : a ∈ Γ) (h : reductionCode r q a = reductionCode r q g) : HasUnitFactorization v P (q 1) a := by
  -- Write a⁻¹ v = P u, then q 1 pairs with u to λ a⁻¹ v, a unit by code.
  have hz := mulVec_mem_annihilatorLattice (Γ.inv_mem ha) hv
  rw [← S.gen] at hz
  obtain ⟨u, hu⟩ := hz
  rw [mulVecLin_apply] at hu
  refine ⟨u, ?_, ?_⟩
  · rw [← mulVec_mulVec, hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · by_contra hnu
    have hdiv : 2 ∣ q 1 ⬝ᵥ u := by
      rwa [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd, Nat.cast_ofNat] at hnu
    have hs := S.dotProduct_mulVec_eq Γ.one_mem u
    rw [inv_one, Units.val_one, one_mulVec, hu] at hs
    have e := ((S.reductionCode_eq_iff ha hg).mp h v hv).symm
    rw [hs, ← sub_eq_zero, ← map_sub, reduce_eq_zero_iff] at e
    have hd := (pow_dvd_pow 2 (Nat.add_le_add_left hr t)).trans e
    apply hit
    have he : (2 : ℤ_[2]) ^ (t+1) ∣ 2 ^ t * (q 1 ⬝ᵥ u) :=
      pow_succ (2 : ℤ_[2]) t ▸ mul_dvd_mul_left _ hdiv
    exact (dvd_sub_left he).mp hd

end OrbitLatticePresentation

variable {x : I → ℤ} {A C M : ℕ}

lemma OrbitLatticePresentation.smallRow (S : OrbitLatticePresentation Γ (Int.cast ∘ x) t P q) (hx : ∀ i, (x i).natAbs ≤ 2 ^ (A*r))
    (lo : A*r + C*r ≤ t) (hi : t ≤ M*r) {h} (hh : h ∈ Γ) (e : reductionCode r q h = reductionCode r q 1) :
    HasSmallRowCongruence C M r P (q 1) h := by
  have ei : reductionCode r q h⁻¹ = reductionCode r q 1 := by
    simpa using S.finiteActionCode.stable 1 Γ.one_mem h hh e.symm h⁻¹ (Γ.inv_mem hh)
  intro b k hM hb hk
  -- Shift by k−t; size bound follows since r + k + A r ≤ b + t.
  refine ⟨(2 ^ (k-t) : ℤ) • x, fun i => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 by rfl]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hx i))).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have cast : (Int.cast : ℤ → ℤ_[2]) ∘ ((2 ^ (k-t) : ℤ) • x) = (2 ^ (k-t) : ℤ_[2]) • (Int.cast ∘ x) := by
      ext i : 1
      simp
    have probe := S.probe _ (Γ.inv_mem hh)
    rw [inv_inv] at probe
    rw [cast, smul_vecMul, probe, smul_smul, ← pow_add, Nat.sub_add_cancel (hi.trans (hM.trans hb))]
    ext i : 1
    exact (reduce_mul_pow_eq_iff ..).mpr (congrFun ei i)

lemma exists_maximal_annihilation_depth {a b : ℕ} (h : ¬ Separated (orbit Γ v) a b) :
    ∃ (x : I → ℤ) (t : ℕ), (∀ i, (x i).natAbs ≤ 2 ^ a) ∧ a + b ≤ t ∧
      v ∈ annihilatorLattice Γ (Int.cast ∘ x) t ∧ ∃ g ∈ Γ, ¬ 2 ^ (t+1) ∣ (Int.cast ∘ x) ⬝ᵥ g⁻¹.val *ᵥ v := by
  classical
  unfold Separated at h
  push Not at h
  obtain ⟨x, hx, he, z, hz, hnz⟩ := h
  have bad : ∃ n, ∃ y ∈ orbit Γ v, ¬ 2 ^ n ∣ (Int.cast ∘ x) ⬝ᵥ y := by
    by_contra! hall
    exact hnz (PadicInt.ext_of_toZModPow.mp fun n => by rw [map_zero, reduce_eq_zero_iff]; exact hall n z hz)
  obtain ⟨y, hy, hbad⟩ := Nat.find_spec bad
  have lt : a+b < Nat.find bad := lt_of_not_ge (fun le => hbad ((pow_dvd_pow _ le).trans (he y hy)))
  refine ⟨x, Nat.find bad - 1, hx, by omega, ?_, ?_⟩
  · intro g hg
    by_contra h
    exact Nat.find_min bad (show Nat.find bad - 1 < _ from by omega) ⟨_, ⟨⟨g,hg⟩, rfl⟩, h⟩
  · obtain ⟨g, rfl⟩ := hy
    exact ⟨_, Γ.inv_mem g.prop, by rwa [inv_inv, Nat.sub_add_cancel (by omega)]⟩

/-- Failure of separation yields two prescribed congruence classes of returns.
The bit precision can be enlarged to control the depth of simultaneous divisibility. -/
public lemma exists_orbitCodePair_of_not_separated {r₀ : ℕ} (hr : 1 ≤ r₀) (hac : 0 < A+C)
    (h : ¬ Separated (orbit Γ v) (A*r₀) (C*r₀)) :
    ∃ r ≥ r₀, ∃ V : OrbitCodePair I r, V.IsValid C (2*(A+C)) Γ v := by
  obtain ⟨x, t, hx, ht, hv, g, hg, hit⟩ := exists_maximal_annihilation_depth h
  rw [← Nat.add_mul, Nat.mul_comm] at ht
  -- Enlarging r recovers a bound on necessary bit offset.
  let r := t / (A+C)
  have hr' : r₀ ≤ r := (Nat.le_div_iff_mul_le hac).mpr ht
  obtain ⟨P, q, S⟩ := exists_orbitLatticePresentation Γ (Int.cast ∘ x) t
  refine ⟨r, hr', ⟨P, q 1, g, reductionCode r q⟩, S.finiteActionCode, hg, fun h => S.smallRow (A := A) ?_ ?_ ?_,
    fun _ => S.unitFactorization hg hv hit (hr.trans hr')⟩
  · exact fun i => (hx i).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr'))
  · rw [← Nat.add_mul, Nat.mul_comm]
    exact Nat.div_mul_le_self ..
  · rw [Nat.mul_right_comm]
    apply le_of_lt
    exact (Nat.div_lt_iff_lt_mul hac).mp (show r < 2*r by omega)

end OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds
