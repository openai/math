module

public import OAI.NumberTheory.Transcendence.Groups.Group.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Computability.Primrec.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Word
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Elimination

/-!
# §A.3: a bound for equations of the group

We give an explicit primitive recursive degree bound to cut out a subgroup
G of GL from:

* generation of its identity component by Galois conjugates of a bounded
  weight cocharacter;
* density of a set integral at the prime 2.

The first gives a parametrization of the connected component, yielding a
bound by effective elimination. The second gives a uniform component bound
by a congruence argument.

## Level four and connected components

An integral 2-adic matrix congruent to 1 mod 4, viewed as a complex
point, is in the connected component of 1 in any closed subgroup
containing it. Indeed on every tensor expression a finite geometric
sum is invertible (odd lengths and length two suffice), ruling out
nontrivial periodicity of matrix coefficients. Thus the matrix can't
cyclically permute the connected components.

This yields a uniform bound on the number of components of the
Zariski closure of any subgroup in GLₙ(ℤ₂).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open Matrix hiding map

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma isUnit_one_add_two_mul (A : Matrix n n ℤ_[2]) :
    IsUnit (1 + 2 * A) := by
  have h : (2 : Matrix n n (ZMod 2)) = 0 := by
    simpa [map_ofNat] using congrArg (algebraMap (ZMod 2) (Matrix n n (ZMod 2))) (ZMod.natCast_self 2)
  rw [isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, RingHom.map_det, map_add, map_one,
    map_mul, map_ofNat, h, zero_mul, add_zero, det_one]
  exact one_ne_zero

private lemma four_dvd (A : Matrix n n ℤ_[2])
    (h : (PadicInt.toZModPow 2).mapMatrix A = 0) :
    ∃ B, A = 2 * (2 * B) := by
  have he i j : (↑(2:ℕ) : ℤ_[2]) ^ 2 ∣ A i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact congrArg (fun X => X i j) h
  choose B hB using he
  refine ⟨Matrix.of B, ?_⟩
  ext i j
  rw [hB i j, Nat.cast_ofNat, sq, mul_assoc]
  simp [two_mul]

private lemma isUnit_geomSum_modFour (f : ℤ_[2] →+* ℂ) (A : Matrix n n ℤ_[2])
    (h : (PadicInt.toZModPow 2).mapMatrix A = 1)
    {m : ℕ} (hm : Odd m ∨ m = 2) :
    IsUnit (∑ i ∈ Finset.range m, (f.mapMatrix A) ^ i) := by
  set D := ∑ i ∈ Finset.range m, A ^ i
  suffices IsUnit (f.mapMatrix D) by simpa only [D, map_sum, map_pow]
  obtain ⟨B, hB⟩ := four_dvd (D - (m : Matrix n n ℤ_[2])) (by
    unfold D
    rw [map_sub, map_sum, map_natCast]
    simp only [map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_self])
  rw [sub_eq_iff_eq_add.mp hB]
  rcases hm with ⟨k, rfl⟩ | rfl
  · rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ← add_assoc,
      ← mul_add, add_comm _ 1]
    exact (isUnit_one_add_two_mul _).map _
  · rw [Nat.cast_ofNat, add_comm _ 2, ← mul_one_add, map_mul, map_ofNat]
    refine IsUnit.mul ?_ ((isUnit_one_add_two_mul _).map _)
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : ℂ) ≠ 0 from two_ne_zero)).map
      (algebraMap ℂ (Matrix n n ℂ))

-- If a matrix coefficient is periodic under right multiplication by g
-- and a geometric sum invertible, it's actually invariant.
private lemma coeff_period {X : Type} [Group X] (r : X →* GL n ℂ)
    (F : X → ℂ) (u v : n → ℂ)
    (hr : ∀ x, F x = v ⬝ᵥ ((r x).val *ᵥ u))
    {g : X} {m : ℕ} (h : ∀ x, F (x * g^m) = F x)
    (hd : IsUnit (∑ i ∈ Finset.range m, (r g).val ^ i)) :
    ∀ x, F (x * g) = F x := by
  let N : Submodule ℂ (n → ℂ) :=
    { carrier := {w | ∀ x, v ⬝ᵥ ((r x).val *ᵥ w) = 0}
      zero_mem' := fun _ => by simp
      add_mem' := fun ha hb x => by rw [mulVec_add, dotProduct_add, ha x, hb x, add_zero]
      smul_mem' := fun _ _ ha x => by rw [mulVec_smul, dotProduct_smul, ha x, smul_zero] }
  have iff (y : X) : (∀ x, F (x * y) = F x) ↔ ((r y).val - 1) *ᵥ u ∈ N := by
    refine forall_congr' fun x => ?_
    rw [hr, hr, map_mul, Units.val_mul, sub_mulVec, one_mulVec, mulVec_sub,
      dotProduct_sub, sub_eq_zero, mulVec_mulVec]
  rw [iff]
  let D := ∑ i ∈ Finset.range m, (r g).val ^ i
  have hi : Function.Injective D.mulVecLin := mulVec_injective_iff_isUnit.mpr hd
  have maps : ∀ w ∈ N, D.mulVecLin w ∈ N := by
    intro w hw
    rw [mulVecLin_apply, sum_mulVec]
    refine N.sum_mem fun i _ x => ?_
    simpa only [mulVec_mulVec, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      using hw (x * g^i)
  have surj : Function.Surjective (D.mulVecLin.restrict maps) :=
    LinearMap.surjective_of_injective fun _ _ e =>
      Subtype.ext (hi (congrArg Subtype.val e))
  have mem : D *ᵥ (((r g).val - 1) *ᵥ u) ∈ N := by
    rw [mulVec_mulVec, geom_sum_mul, ← Units.val_pow_eq_pow_val, ← map_pow]
    exact (iff _).mp h
  obtain ⟨w, e⟩ := surj ⟨_, mem⟩
  have ew : w.val = ((r g).val - 1) *ᵥ u := hi (congrArg Subtype.val e)
  exact ew ▸ w.prop

open Matrix.GeneralLinearGroup (map)

variable {G : Subgroup (GL n ℂ)}

private lemma cong_step (hG : ZClosed (G : Set (GL n ℂ)))
    (f : ℤ_[2] →+* ℂ) (g : GL n ℤ_[2]) (hg : map f g ∈ G)
    (h : map (PadicInt.toZModPow 2) g = 1)
    {m : ℕ} (hm : Odd m ∨ m = 2)
    (he : map f g ^ m ∈ zIdentityComponent G) :
    map f g ∈ zIdentityComponent G := by
  classical
  let a : G := ⟨_, hg⟩
  let S := (zIdentityComponent G).subgroupOf G
  let F : G → ℂ := (S : Set G).piecewise (fun _ => 1) (fun _ => 0)
  let : Affine G := hG.affine
  have hF : Regular F := regular_const.piecewise regular_const
    (zOpen_zIdentityComponent G) (zOpen_zIdentityComponent G).zClosed_subgroup
  have hp (x : G) : F (x * a^m) = F x := by
    have : (x * a^m) ∈ (S : Set G) ↔ x ∈ (S : Set G) :=
      S.mul_mem_cancel_right he
    simp only [F, piecewise, this]
  obtain ⟨e, u, v, hr⟩ := hF.exists_coeff_on
  have inv : F (1 * a) = F 1 := by
    refine coeff_period (e.eval.comp G.subtype) F u v hr hp ?_ 1
    change IsUnit (∑ i ∈ Finset.range m, (e.eval (map f g)).val ^ i)
    rw [← TensorExpr.map_eval]
    refine isUnit_geomSum_modFour f (e.eval g).val ?_ hm
    exact congrArg Units.val (show map (PadicInt.toZModPow 2) (e.eval g) = 1 by
      rw [TensorExpr.map_eval, h, map_one])
  change a ∈ S
  by_contra hn
  unfold F at inv
  rw [one_mul, piecewise_eq_of_notMem _ _ _ hn,
    piecewise_eq_of_mem _ _ _ S.one_mem] at inv
  exact zero_ne_one inv

/-- Level-four congruence places a matrix in the identity component. -/
lemma cong_mem_component (hG : ZClosed (G : Set (GL n ℂ)))
    (f : ℤ_[2] →+* ℂ) (g : GL n ℤ_[2]) (hg : map f g ∈ G)
    (h : map (PadicInt.toZModPow 2) g = 1) :
    map f g ∈ zIdentityComponent G := by
  have aux (m : ℕ) (hm : 0 < m) (he : map f g ^ m ∈ zIdentityComponent G) :
      map f g ∈ zIdentityComponent G := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ho
      · apply ih k (by omega) (by omega)
        rw [← map_pow]
        refine cong_step hG f _ (by rw [map_pow]; exact G.pow_mem hg k)
          (by rw [map_pow, h, one_pow]) (.inr rfl) ?_
        rwa [map_pow, sq, ← pow_add]
      · exact cong_step hG f g hg h (.inl ho) he
  exact aux _ (Nat.pos_of_ne_zero (zIdentityComponent_relIndex_ne_zero G))
    (((zIdentityComponent G).subgroupOf G).pow_index_mem ⟨_, hg⟩)

lemma cong_conj_mem_component (hG : ZClosed (G : Set (GL n ℂ)))
    (f : ℤ_[2] →+* ℂ) (b : GL n ℂ) (g : GL n ℤ_[2])
    (hg : b * map f g * b⁻¹ ∈ G)
    (h : map (PadicInt.toZModPow 2) g = 1) :
    b * map f g * b⁻¹ ∈ zIdentityComponent G := by
  let c : GL n ℂ →* GL n ℂ := MulAut.conj b
  have hc : Regular c := (regular_mulAut_conj b).mulEquiv_toMonoidHom
  have he := hc.map_zIdentityComponent_le (G.comap c)
  rw [Subgroup.map_comap_eq_self_of_surjective (show Function.Surjective c from
    (MulAut.conj b).surjective)] at he
  have hz : ZClosed (G.comap c : Set (GL n ℂ)) := hG.preimage hc
  exact he ⟨_, cong_mem_component hz f g hg h, rfl⟩

/-- Zariski closure of a set integral at 2 up to change of basis. -/
def TwoDense (G : Subgroup (GL n ℂ)) : Prop :=
  ∃ (f : ℤ_[2] →+* ℂ) (b : GL n ℂ) (s : Set (GL n ℂ)),
    zClosure s = G ∧ ∀ x ∈ s, ∃ g : GL n ℤ_[2], b * map f g * b⁻¹ = x

lemma TwoDense.zClosed (hd : TwoDense G) : ZClosed (G : Set (GL n ℂ)) :=
  let ⟨_, _, _, he, _⟩ := hd; he ▸ zClosed_zClosure

/-- Uniform bound on the number of components. -/
lemma TwoDense.index_le (hd : TwoDense G) :
    (zIdentityComponent G).relIndex G ≤ Nat.card (GL n (ZMod 4)) := by
  have hG := hd.zClosed
  obtain ⟨f, b, s, hs, hi⟩ := hd
  let ρ : GL n ℤ_[2] →* GL n ℂ := (MulAut.conj b).toMonoidHom.comp (map f)
  let S := (zIdentityComponent G).subgroupOf G
  have rep (i : G ⧸ S) : ∃ x : G, QuotientGroup.mk x = i ∧ ∃ g, ρ g = x.val := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective i
    have hc : a ∈ zClosure (Subtype.val ⁻¹' s) := by
      have hsub : s ⊆ G := subset_zClosure.trans (subset_of_eq hs)
      rw [zClosure_subtype, mem_preimage]
      refine zClosure_mono (s := s) ?_ ?_
      · exact fun x hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩
      rw [hs]
      exact a.prop
    let := zariski G
    obtain ⟨x, hx, hxs⟩ := mem_closure_iff.mp hc _
      ((zOpen_zIdentityComponent G).preimage
        ((regular_const (y := a⁻¹)).mul regular_id'))
      (show a⁻¹ * a ∈ S by simp)
    exact ⟨x, (QuotientGroup.eq.mpr hx).symm, hi _ hxs⟩
  choose x hx hr using rep
  choose g hg using hr
  refine Nat.card_le_card_of_injective (fun i => map (PadicInt.toZModPow 2) (g i)) ?_
  intro i j e
  rw [← hx i, ← hx j, QuotientGroup.eq]
  change (x i).val⁻¹ * (x j).val ∈ zIdentityComponent G
  rw [← hg, ← hg, ← map_inv, ← map_mul]
  apply cong_conj_mem_component hG
  · change ρ _ ∈ G
    rw [map_mul, map_inv, hg, hg]
    exact G.mul_mem (G.inv_mem (x i).prop) (x j).prop
  · rw [map_mul, map_inv, inv_mul_eq_one]
    exact e

/-! ## Explicit bounds -/

namespace A3

open Fintype (card)

def componentBound (k : ℕ) := 4 ^ (k^2)

lemma index_le_componentBound (hd : TwoDense G) :
    (zIdentityComponent G).relIndex G ≤ componentBound (card n) :=
  calc
    _ ≤ Nat.card (GL n (ZMod 4)) := hd.index_le
    _ ≤ Nat.card (n → n → ZMod 4) := Nat.card_le_card_of_injective
      (fun x i j => x.val i j) (fun _ _ e => Units.ext (Matrix.ext fun i j => congrFun (congrFun e i) j))
    _ = _ := by simp [componentBound, ZMod.card, sq, pow_mul]

lemma componentBound_primrec : Primrec componentBound :=
  let hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  hp.comp (.const 4) (hp.comp .id (.const 2))

/-- A positive exponent killing the component group. -/
def componentExp (k : ℕ) := (componentBound k).factorial

lemma componentExp_pos (k : ℕ) : 0 < componentExp k := Nat.factorial_pos _

lemma componentExp_primrec : Primrec componentExp := by
  refine Primrec.comp (f := Nat.factorial) ?_ componentBound_primrec
  have h : Primrec₂ (fun (_ : ℕ) (s : ℕ × ℕ) => s.1.succ * s.2) :=
    Primrec.nat_mul.comp (.comp .succ (.comp .fst .snd)) (.comp .snd .snd)
  refine (Primrec.nat_rec' .id (.const 1) h).of_eq ?_
  intro k
  change Nat.rec (motive := fun _ => ℕ) 1 (fun i t => i.succ * t) k = _
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (k.succ * ·) ih).trans (Nat.factorial_succ k).symm

lemma pow_componentExp_mem (hd : TwoDense G) {g} (hg : g ∈ G) :
    g ^ componentExp (card n) ∈ zIdentityComponent G := by
  obtain ⟨m, he⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero
    (zIdentityComponent_relIndex_ne_zero G)) (index_le_componentBound hd)
  rw [componentExp, he, pow_mul]
  exact (zIdentityComponent G).pow_mem
    (((zIdentityComponent G).subgroupOf G).pow_index_mem ⟨g, hg⟩) m

def elimBound (n D : ℕ) := ((2 * D) ^ (4 * (n + 2)) + D + 1)^n

/-- Degree bound for a connected group parametrized as below. -/
def connectedBound (k W : ℕ) :=
  elimBound (4*k^2) (3 + 2*k^2*W)

/-- Total degree bound to cut out G in matrix and inverse entries. -/
def degreeBound (k W : ℕ) := componentBound k * connectedBound k W

lemma degreeBound_primrec : Primrec₂ degreeBound := by
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have he : Primrec₂ elimBound :=
    hp.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (hp.comp (Primrec.nat_mul.comp (.const 2) .snd)
        (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp .fst (.const 2)))) .snd)
      (.const 1)) .fst
  exact Primrec.nat_mul.comp (componentBound_primrec.comp .fst)
    (he.comp (Primrec.nat_mul.comp (.const 4) (hp.comp .fst (.const 2)))
      (Primrec.nat_add.comp (.const 3)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (hp.comp .fst (.const 2))) .snd)))

/-! ## Word generation -/

open scoped Pointwise

private lemma regular_weightedBasisHom (w : n → ℤ) (b : GL n ℂ) :
    Regular (weightedBasisHom w b) := by
  have h : Regular (fun x : ℂˣ => (weightDiag w x).val) := by
    refine regular_matrix fun i j => ?_
    simp_rw [weightDiag_val, diagonal_apply]
    split_ifs
    · exact (regular_id'.zpow _).units_val
    · exact regular_const
  have h' : Regular (weightDiag w (R := ℂ)) :=
    regular_units_iff.mpr ⟨h, (h.comp regular_id'.inv).congr (by simp)⟩
  exact (regular_const.mul h').mul regular_const

/-- Bounded product of conjugate cocharacters. -/
lemma exists_word_weighted (w : n → ℤ) (b : GL n ℂ) :
    ∃ l : List GalC,
      (l.map (fun σ => range (weightedBasisHom w (twist σ b)))).prod =
        (zSubgroupClosureOver ℚ (range (weightedBasisHom w b)) : Set (GL n ℂ)) ∧
      l.length ≤ 2 * card n ^ 2 := by
  have ht σ : twist σ '' range (weightedBasisHom w b) =
      range (weightedBasisHom w (twist σ b)) := by
    rw [← range_comp]
    have he : twist σ ∘ weightedBasisHom w b =
        weightedBasisHom w (twist σ b) ∘ twist σ :=
      funext fun _ => map_weightedBasisHom _ _ _ σ.toRingHom
    rw [he, (twist_surjective σ).range_comp]
  rw [zSubgroupClosureOver_eq_iUnion]
  simp only [Fixes.rat, iUnion_true, ht]
  obtain ⟨l, e, h⟩ := exists_list_prod_eq_zSubgroupClosure
    (u := fun σ => range (weightedBasisHom w (twist σ b))) (fun _ => ⟨1, map_one _⟩)
    (fun _ => by
      rw [← image_univ]
      exact zIrreducible_univ_units.image (regular_weightedBasisHom w _))
    (fun _ => (regular_weightedBasisHom w _).zConstructible_range)
  exact ⟨l, e, h.trans (Nat.mul_le_mul_left _ (zdim_le_univ.trans zdim_univ_GL.le))⟩

/-! ## Word complexity -/

open EffectiveNull

section

variable {X ι : Type} {c : X → ι → ℂ} {d e : ℕ}

private lemma degree_mul {f g : X → GL n ℂ}
    (hf : ∀ i, DegreeLE c d (fun x => glEntries (f x) i))
    (hg : ∀ i, DegreeLE c e (fun x => glEntries (g x) i)) :
    ∀ i, DegreeLE c (d+e) (fun x => glEntries (f x * g x) i) := by
  rintro ⟨(_|_), i, j⟩
  · simp_rw [glEntries, Units.val_mul, mul_apply]
    exact DegreeLE.sum (fun k => (hf (false, i, k)).mul (hg (false, k, j))) _
  · simp_rw [glEntries, _root_.mul_inv_rev, Units.val_mul, mul_apply]
    rw [add_comm]
    exact DegreeLE.sum (fun k => (hg (true, i, k)).mul (hf (true, k, j))) _

private lemma degree_weighted {w : n → ℤ} (hw : ∀ i, (w i).natAbs ≤ d)
    (b : GL n ℂ) {u : X → ℂˣ}
    (hu : DegreeLE c 1 (fun x => (u x).val))
    (hv : DegreeLE c 1 (fun x => ((u x)⁻¹).val)) :
    ∀ i, DegreeLE c d (fun x => glEntries (weightedBasisHom w b (u x)) i) := by
  have aux (z : ℤ) (hz : z.natAbs ≤ d) :
      DegreeLE c d (fun x => (u x ^ z).val) := by
    cases z with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact (hu.pow n).mono (by rwa [mul_one])
    | negSucc n =>
      simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact (hv.pow _).mono (by rwa [mul_one])
  simp_rw [weightedBasisHom_apply]
  apply degree_mul (e := 0) _ (fun _ => degreeLE_const _)
  rw [← zero_add d]
  apply degree_mul (fun _ => degreeLE_const _)
  rintro ⟨(_|_), i, j⟩
  · simp_rw [glEntries, weightDiag_val, diagonal_apply]
    split_ifs
    · exact aux _ (hw _)
    · exact degreeLE_const _
  · simp_rw [glEntries, ← map_inv, weightDiag_val, diagonal_apply, inv_zpow, ← zpow_neg]
    split_ifs
    · exact aux _ (by rw [Int.natAbs_neg]; exact hw _)
    · exact degreeLE_const _

end

private def toric {k : ℕ} (x : Fin k → ℂˣ) : Bool × Fin k → ℂ
  | (false, i) => (x i).val
  | (true, i) => ((x i)⁻¹).val

variable {w : n → ℤ} {W : ℕ}

private lemma parametrize (hw : ∀ i, (w i).natAbs ≤ W)
    (b : GL n ℂ) (l : List GalC) :
    ∃ f : (Fin l.length → ℂˣ) → GL n ℂ,
      range f = (l.map (fun σ => range (weightedBasisHom w (twist σ b)))).prod ∧
      ∀ i, DegreeLE toric (l.length * W) (fun x => glEntries (f x) i) := by
  induction l with
  | nil =>
    exact ⟨fun _ => 1, range_const, fun _ => degreeLE_const _⟩
  | cons σ l ih =>
    obtain ⟨f, e, hf⟩ := ih
    let h := weightedBasisHom w (twist σ b)
    rw [List.length_cons]
    refine ⟨fun x => h (x 0) * f (Fin.tail x), ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, ← e]
      apply Subset.antisymm (range_subset_iff.mpr fun _ =>
        mul_mem_mul (mem_range_self _) (mem_range_self _))
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨Fin.cons a y, by simp only [Fin.cons_zero, Fin.tail_cons]⟩
    · rw [Nat.succ_mul, add_comm _ W]
      apply degree_mul (degree_weighted hw _
        (degreeLE_coord (c := toric) (false, 0))
        (degreeLE_coord (c := toric) (true, 0)))
      refine fun i => (hf i).comp_one ?_
      rintro ⟨(_|_), j⟩
      · exact degreeLE_coord (c := toric) (false, j.succ)
      · exact degreeLE_coord (c := toric) (true, j.succ)

private lemma tests_weighted (hw : ∀ i, (w i).natAbs ≤ W)
    (b : GL n ℂ) :
    ByTests glEntries (connectedBound (card n) W)
      (fun x => x ∈ zSubgroupClosureOver ℚ (range (weightedBasisHom w b))) := by
  obtain ⟨l, he, hl⟩ := exists_word_weighted w b
  obtain ⟨f, e, hf⟩ := parametrize hw b l
  let D := 3 + 2 * card n ^ 2 * W
  have hD : 3 ≤ D := Nat.le_add_right ..
  have hd : l.length * W ≤ D := (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left ..)
  have hc : card (Bool × Fin l.length) ≤ 4 * card n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  let eqn i (z : Bool × Fin l.length → ℂ) := z (false, i) * z (true, i) - 1
  have hb z : z ∈ range toric ↔ ∀ i, eqn i z = 0 := by
    simp only [eqn, sub_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact (x i).val_inv
    · intro h
      refine ⟨fun i => ⟨_, _, h i, (mul_comm ..).trans (h i)⟩, ?_⟩
      funext p
      rcases p with ⟨(_|_), _⟩ <;> rfl
  have hbe i : DegreeLE id D (eqn i) :=
    (((degreeLE_coord (false, i)).mul (degreeLE_coord (true, i))).sub (degreeLE_const 1)).mono
      (by omega)
  refine ((byTests_image (c := glEntries) (v := glEntries ∘ f) hD hb hbe
      (fun i => (hf i).mono hd)).mono
      (eliminationBound_mono hc le_rfl (by omega))).congr ?_
  intro x
  rw [range_comp, e, he]
  apply propext
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨y, hy, h⟩
  have : y = x := Units.ext (Matrix.ext fun i j => congrFun h (false, i, j))
  exact this ▸ hy

private lemma degree_left (a : GL n ℂ) :
    ∀ i, DegreeLE glEntries 1 (fun x => glEntries (a*x) i) :=
  degree_mul (f := fun _ => a) (g := fun x => x) (c := glEntries)
    (d := 0) (e := 1) (fun _ => degreeLE_const _) degreeLE_coord

private lemma cutOut_of_tests {d}
    (h : ByTests glEntries d (fun x => x ∈ G)) (hi : ZIrreducible (G : Set (GL n ℂ))) :
    CutOut glEntries d (G : Set (GL n ℂ)) := by
  refine h.cutOut_subgroup degree_left
    (fun a => degree_mul (g := fun _ => a) (f := fun x => x) (c := glEntries)
      (d := 1) (e := 0) degreeLE_coord (fun _ => degreeLE_const _)) ?_ ?_
  · rintro ⟨(_|_), i, j⟩
    · exact degreeLE_coord (c := glEntries) (true, i, j)
    · simp_rw [glEntries, inv_inv]
      exact degreeLE_coord (c := glEntries) (false, i, j)
  · intro s hs hf
    let t := {p ∈ s | ∃ x ∈ G, p x ≠ 0}
    have : Finite t := hs.subset (sep_subset ..)
    have hc (i : t) : ZClosed {x | i.val x = 0} := by
      obtain ⟨p, _, he⟩ := degreeLE_iff.mp (hf i.val i.prop.1)
      exact ((regular_glEntries.mv_aeval p).congr he).zClosed_eq_zero
    by_contra! hbad
    obtain ⟨i, hsub⟩ := hi.subset_iUnion hc (fun x hx =>
      let ⟨p, hp, h0, hne⟩ := hbad x hx
      mem_iUnion.mpr ⟨⟨p, hp, hne⟩, h0⟩)
    obtain ⟨x, hx, hne⟩ := i.prop.2
    exact hne (hsub hx)

private lemma cutOut_of_component {d}
    (h : CutOut glEntries d (zIdentityComponent G : Set (GL n ℂ))) :
    CutOut glEntries ((zIdentityComponent G).relIndex G * d) (G : Set (GL n ℂ)) := by
  let S := (zIdentityComponent G).subgroupOf G
  have : Finite (G ⧸ S) := Nat.finite_of_card_ne_zero (zIdentityComponent_relIndex_ne_zero G)
  let := Fintype.ofFinite (G ⧸ S)
  choose a ha using (QuotientGroup.mk_surjective (s := S))
  have he : (G : Set (GL n ℂ)) =
      ⋃ i, (fun x => (a i).val⁻¹ * x) ⁻¹' (zIdentityComponent G : Set (GL n ℂ)) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      let y : G := ⟨_, hx⟩
      exact ⟨y, (QuotientGroup.eq (s := S) (b := y)).mp (ha y)⟩
    · rintro ⟨i, hi⟩
      rw [← mul_inv_cancel_left (a i).val x]
      exact G.mul_mem (a i).prop (zIdentityComponent_le G hi)
  change CutOut glEntries (Nat.card (G ⧸ S) * d) _
  rw [Nat.card_eq_fintype_card, he]
  exact CutOut.iUnion fun _ => h.preimage_one (degree_left _)

/-! ## Conclusion -/

variable {b : GL n ℂ}

/-- A uniform degree bound for equations, with field of definition K (e.g. ℚ).
The generation hypothesis `he` can come from MT generation by the Hodge
cocharacter and its conjugates. `TwoDense` is supplied in applications by
a dense Galois image with an invariant lattice at 2. -/
lemma mem_iff_degreeBound
    (hd : TwoDense G) (hw : ∀ i, (w i).natAbs ≤ W)
    (he : zIdentityComponent G =
      zSubgroupClosureOver ℚ (range (weightedBasisHom w b)))
    {K : Type} [Field K] [Algebra K ℂ]
    (hr : DefinedOver K (G : Set (GL n ℂ))) (x : GL n ℂ) :
    x ∈ G ↔ ∀ p ∈ GLRelations K G,
      p.totalDegree ≤ degreeBound (card n) W →
        MvPolynomial.aeval (glEntries x) p = 0 := by
  have hc : CutOut glEntries (degreeBound (card n) W) (G : Set (GL n ℂ)) :=
    (cutOut_of_component (cutOut_of_tests
      (he.symm ▸ tests_weighted hw b) (zIrreducible_zIdentityComponent G))).mono
      (Nat.mul_le_mul_right _ (index_le_componentBound hd))
  refine ⟨fun hx _ hp _ => mem_GLRelations.mp hp x hx, fun h => (hc.mem_iff x).mpr ?_⟩
  intro p hp hp0
  let c := Module.Free.chooseBasis K ℂ
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map c p
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hv := h (q i) (hr.mem_GLRelations_of_sum c.linearIndependent
      (mem_GLRelations.mpr hp0) i hi) (le_trans
        (Finset.sup_mono (support_subset_of_eq_sum_map c.linearIndependent rfl hi)) hp)
  rw [map_smul, MvPolynomial.aeval_map_algebraMap, hv, smul_zero]

end A3

end OAI.NumberTheory.Transcendence.Groups
