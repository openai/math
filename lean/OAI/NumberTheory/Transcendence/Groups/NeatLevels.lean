module

public import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis
import OAI.NumberTheory.Transcendence.Deep.Leading.Spot
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Normed

/-!
# Neat levels

A compact open adelic level can be chosen so that the eigenvalues of all
of its elements at a prescribed prime generate a torsion-free subgroup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Modularity Topology

section Local

variable (p : Nat.Primes)

private lemma inv_prime_pos : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr p.prop.pos)

private lemma inv_prime_lt_one : (p.val : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.prop.one_lt)

private lemma norm_eq_one_of_norm_sub_one_lt {x : ℂ_[p]}
    (hx : ‖x - 1‖ < (p.val : ℝ)⁻¹) : ‖x‖ = 1 := by
  rw [sub_eq_add_neg] at hx
  rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (hx.trans ((inv_prime_lt_one p).trans_le ?_))]
  · simp
  · exact le_max_of_le_right (by simp)

private def principalUnitSubgroup : Subgroup ℂ_[p]ˣ where
  carrier := {x | ‖x.val - 1‖ < (p.val : ℝ)⁻¹}
  one_mem' := by simpa using inv_prime_pos p
  mul_mem' := by
    intro x y hx hy
    change ‖x.val * y.val - 1‖ < _
    rw [show x.val * y.val - 1 = x.val * (y.val - 1) + (x.val - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ hx)
    rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt p hx, one_mul]
  inv_mem' := by
    intro x hx
    change ‖(x⁻¹).val - 1‖ < _
    rwa [norm_sub_rev, ← one_mul ‖_‖, ← norm_eq_one_of_norm_sub_one_lt p hx, ← norm_mul,
      mul_sub, mul_one, Units.mul_inv]

lemma eq_one_of_isOfFinOrder_of_norm_sub_one_lt {x : ℂ_[p]ˣ} (hx : ‖x.val - 1‖ < (p.val : ℝ)⁻¹)
    (ht : IsOfFinOrder x) : x = 1 := by
  by_contra h
  have hg : orderOf x.val ≠ 1 := fun e => h (Units.ext (orderOf_eq_one_iff.mp e))
  obtain ⟨q, hq, k, he⟩ := Nat.exists_prime_and_dvd hg
  have htp : 0 < orderOf x.val := ((Units.coeHom _).isOfFinOrder ht).orderOf_pos
  have hr : IsPrimitiveRoot (x.val ^ k) (q ^ (0 + 1)) := by
    rw [pow_one]
    exact (IsPrimitiveRoot.orderOf _).pow htp (he.trans (mul_comm ..))
  have : Fact q.Prime := ⟨hq⟩
  have hsmall : ‖x.val ^ k - 1‖ < (p.val : ℝ)⁻¹ := (principalUnitSubgroup p).pow_mem hx k
  have key : ‖(q : ℂ_[p])‖ < (p.val : ℝ)⁻¹ := by
    rw [← hr.ultra_norm_sub_one_pow]
    exact lt_of_le_of_lt
      (pow_le_of_le_one (norm_nonneg _) (hsmall.trans (inv_prime_lt_one p)).le
        (Nat.totient_pos.mpr (pow_pos hq.pos _)).ne') hsmall
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) q, norm_algebraMap'] at key
  rcases eq_or_ne p.val q with rfl | hne
  · rw [Padic.norm_p] at key
    exact lt_irrefl _ key
  · rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop hq).mpr hne)] at key
    exact (inv_prime_lt_one p).not_gt key

end Local

namespace DefinedOver

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {h : DefinedOver ℚ (G : Set (GL n ℂ))}
variable (p : Nat.Primes)

/-- The matrix of a rational adelic group element over `ℂ_[p]`. -/
def atPrime (h : DefinedOver ℚ (G : Set (GL n ℂ))) : h.afGroup →* GL n ℂ_[p] :=
  (GeneralLinearGroup.map ((algebraMap ℚ_[p] ℂ_[p]).comp (Af.eval p))).comp h.afGroup.subtype

/-- The eigenvalues of all level elements at `p` generate a torsion-free subgroup. -/
def IsStronglyNeatAt (K : Subgroup h.afGroup) : Prop :=
  ∀ x ∈ Subgroup.closure {x : ℂ_[p]ˣ | ∃ a ∈ K, x.val ∈ spectrum _ (atPrime p h a).val},
    IsOfFinOrder x → x = 1

lemma atPrime_diagonal (x) (φ : ℂ ≃+* ℂ_[p]) :
    atPrime p h (h.diagonal x) = GeneralLinearGroup.map φ.toRingHom x.val.val := by
  change GeneralLinearGroup.map _
    (GeneralLinearGroup.map _ (coordsLift G ℚ x)) = _
  rw [← map_coordsLift x, ← MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (GeneralLinearGroup.map φ.toRingHom),
    ← GeneralLinearGroup.map_comp, ← GeneralLinearGroup.map_comp]
  congr 2
  exact Subsingleton.elim _ _

lemma IsStronglyNeatAt.levelNeat {p : Nat.Primes} {K : Subgroup h.afGroup}
    (hs : IsStronglyNeatAt p K) :
    LevelNeat K := by
  intro a g hg z hz htz
  obtain ⟨hr, ha⟩ := mem_levelAt.mp hg
  let φ := (Deep.Leading.cp_equiv p).some.symm
  let u := Units.map φ.toMonoidHom
  suffices u z = 1 from Units.map_injective (f := φ.toMonoidHom) φ.injective (by rwa [map_one])
  refine hs _ ?_ (u.isOfFinOrder htz)
  rw [← Subgroup.mem_comap]
  refine (Subgroup.closure_le _).mpr ?_ hz
  intro w hw
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  apply Subgroup.subset_closure
  refine ⟨_, ha, ?_⟩
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, spectrum.units_conjugate',
    atPrime_diagonal _ _ φ]
  change φ w.val ∈ spectrum _ (φ.mapMatrix g.val.val)
  have e : φ.mapMatrix (algebraMap ℂ (Matrix n n ℂ) w.val) =
      algebraMap _ _ (φ w.val) := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite φ]
  rw [spectrum.mem_iff, ← e, ← map_sub, isUnit_map_iff]
  exact spectrum.mem_iff.mp hw

open scoped Matrix.Norms.Elementwise MatrixUltra

/-- Every identity neighborhood contains a compact open level that is strongly neat
at the prescribed prime. -/
theorem exists_stronglyNeatLevel_subset {s : Set h.afGroup} (hs : s ∈ 𝓝 1) :
    ∃ K : Subgroup h.afGroup, IsLevel K ∧ IsStronglyNeatAt p K ∧ (K : Set _) ⊆ s := by
  have : LocallyCompactSpace (Matrix n n Af) :=
    inferInstanceAs (LocallyCompactSpace (_ → _ → Af))
  have : LocallyCompactSpace h.afGroup := h.isClosed_afGroup.locallyCompactSpace
  have : TotallyDisconnectedSpace (GL n Af) :=
    ⟨isTotallyDisconnected_of_image MumfordTate.J.continuous_glEntries.continuousOn
      (fun _ _ e => MumfordTate.J.glEntries_ext (congrFun e))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have hat : Continuous (atPrime p h) :=
    (MumfordTate.J.continuous_GLmap ((algebraMap ℚ_[p] ℂ_[p]).comp (Af.eval p))
      ((continuous_algebraMap _ _).comp (Af.continuous_eval p))).comp continuous_subtype_val
  have hg : {g | ‖(atPrime p h g).val - 1‖ * ‖(1 : Matrix n n ℂ_[p])‖ <
      (p.val : ℝ)⁻¹} ∈ 𝓝 1 := by
    refine (isOpen_lt ((((Units.continuous_val.comp hat).sub continuous_const).norm).mul
        continuous_const) continuous_const).mem_nhds ?_
    simpa using inv_prime_pos p
  obtain ⟨K, hk, hkg⟩ := Subgroup.exists_co (Filter.inter_mem hs hg)
  refine ⟨K, ⟨hk.isCompact, hk.isOpen⟩, ?_, hkg.trans Set.inter_subset_left⟩
  intro x hx
  refine eq_one_of_isOfFinOrder_of_norm_sub_one_lt p
    ((Subgroup.closure_le (principalUnitSubgroup p)).mpr ?_ hx)
  rintro y ⟨a, ha, hy⟩
  refine lt_of_le_of_lt (@spectrum.norm_le_norm_mul_of_mem _ _ _ _ _
    (inferInstanceAs (CompleteSpace (n → n → ℂ_[p]))) _ _ ?_) (hkg ha).2
  rw [← map_one (algebraMap ℂ_[p] (Matrix n n ℂ_[p])), ← spectrum.sub_singleton_eq]
  exact Set.sub_mem_sub hy rfl

end DefinedOver

/-- Adelic levels yield arithmetic groups and admit neat choices. -/
theorem LevelTheory.holds : LevelTheory where
  arithmetic := DefinedOver.IsLevel.arithmetic
  exists_level h := by
    obtain ⟨K, hk, hs, -⟩ := h.exists_stronglyNeatLevel_subset ⟨2, Nat.prime_two⟩ Filter.univ_mem
    exact ⟨K, hk, hs.levelNeat⟩

end OAI.NumberTheory.Transcendence.Groups
