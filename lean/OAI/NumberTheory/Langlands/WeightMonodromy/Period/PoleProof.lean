module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pole
public import OAI.ArithmeticGeometry.Langlands.Adic.Nearest
import OAI.ArithmeticGeometry.Langlands.Adic.PoleRide
import OAI.NumberTheory.Langlands.Param.Generates
import OAI.NumberTheory.Langlands.ClosureHom.Open
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# Uniformizer motion

Combines the local riding lemma with spread base data.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands.Adic

namespace Spread

open Analysis.Langlands ArithmeticGeometry.Langlands Langlands

variable (P : Spread)
local notation "C" => Cp P.p
local notation "C♭" => Tilt P.p (Cp P.p)

local notation "O" => unitBall C
local notation "π" => uniformizerInt P.L

public theorem base_finite : P.base.base.Finite :=
  P.base.base.finite_of_continuous_local P.isometry_base.continuous

lemma f_eq : P.f = resDegree ℚ_[P.p] P.L := by
  apply (pow_right_strictMono₀ (Fact.out : P.p.Prime).one_lt).injective
  dsimp only
  rw [← P.q_eq]
  simpa using P.base.base.local_resCard_eq P.isometry_base.continuous

lemma degree {i : AbsGal P.L} {j : ℕ}
    (h : AbsGal.degree ℚ_[P.p] (P.base.galMap i) =
      Multiplicative.ofAdd ((P.f * j : ℕ) : ZHat)) :
    AbsGal.degree P.L i = Multiplicative.ofAdd (j : ZHat) := by
  rw [AbsGal.degree_galMap _ P.isometry_base.continuous, ← P.f_eq] at h
  apply pow_left_injective P.f_pos.ne'
  dsimp only
  rw [h, Nat.cast_mul]
  exact congrArg Multiplicative.ofAdd (nsmul_eq_mul _ _).symm

lemma ord_p : ord P.L (P.p : P.L) = P.ram := by
  let := normedAlgebraOfIsometry P.base.base P.isometry_base
  rw [ram, absDegree_eq_padic_finrank P.p, ← ramIndex_mul_resDegree, ← P.f_eq,
    Nat.mul_div_cancel _ P.f_pos, max_eq_left (ramIndex_pos _ _)]
  exact Langlands.ord_p ..

def emb : P.L →+* C :=
  (algebraMap _ C).comp (P.base.emb P.base_finite)

lemma norm_emb (x : P.L) : ‖P.emb x‖ = ‖x‖ := by
  have h := (P.base.isometry_bar P.isometry_base.continuous).dist_eq
    (P.base.emb P.base_finite x) 0
  rw [emb, RingHom.comp_apply, norm_algebraMap']
  simpa [norm_algebraMap'] using h.symm

def into : integers P.L →+* O :=
  unitBall.map P.emb (fun x => (P.norm_emb x).le)

lemma into_pow : Depth P.p (P.into π ^ P.ram) 1 ∧
    ∃ u, π ^ P.ram = P.p * u := by
  have h : ‖((π ^ P.ram : integers P.L) : P.L)‖ = ‖(P.p : P.L)‖ := by
    nth_rw 2 [← ordRadius_ord]
    rw [P.ord_p, ordRadius_natCast]
    exact norm_pow _ _
  refine ⟨?_, integers.dvd_iff.mpr (ord_le_ord.mpr h.le)⟩
  rw [← map_pow]
  change ‖P.emb ((π ^ P.ram : integers P.L) : P.L)‖ = _
  rw [P.norm_emb, h, ← P.norm_emb, map_natCast]
  exact cp_depth

lemma into_depth : Depth P.p (P.into π) (1 / P.ram) := by
  have hn : P.emb (π : P.L) ≠ 0 :=
    (map_ne_zero P.emb).mpr (isUnif_uniformizer _).ne_zero
  obtain ⟨d, hd⟩ := exists_depth P.p hn
  change Depth P.p (P.into π) d at hd
  have eq := (hd.pow P.ram).unique P.into_pow.1
  rw [← (eq_div_iff_mul_eq (by exact_mod_cast P.ram_pos.ne')).mpr ((mul_comm ..).trans eq)]
  exact hd

abbrev img := P.base.image P.base_finite

lemma defined (x : P.L) : Defined P.img (P.emb x) :=
  ⟨⟨_, (P.base.mem_image _).mpr ⟨x, rfl⟩⟩, rfl⟩

lemma generates {z : C♭} (hz : z.sharp = P.emb (π : P.L)) :
    Param.Generates z := by
  let M := P.img.map (IsScalarTower.toAlgHom ℚ_[P.p] _ C)
  have : FiniteDimensional ℚ_[P.p] M :=
    (P.img.equivMap _).toLinearEquiv.finiteDimensional
  refine Param.generates_uniformizer _ z M ?_ ?_ ?_
  · rw [hz]
    exact (P.img.mem_map).mpr ⟨_, (P.base.mem_image _).mpr ⟨_, rfl⟩, rfl⟩
  · rw [hz, P.norm_emb]
    exact norm_uniformizer_lt_one _
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (P.img.mem_map).mp hx
    obtain ⟨a, rfl⟩ := (P.base.mem_image _).mp hy
    change ‖P.emb a‖ < 1 → ‖P.emb a‖ ≤ _
    rw [hz, P.norm_emb, P.norm_emb, ← ord_le_ord, coe_uniformizerInt, ord_uniformizer]
    intro ha
    have h : (⟨a, ha.le⟩ : integers P.L) ∈ IsLocalRing.maximalIdeal _ ^ 1 := by
      rw [pow_one]; exact integers.mem_maximalIdeal.mpr ha
    simpa using integers.mem_maximalIdeal_pow.mp h

lemma mem_range {g : Gp P.p}
    (h : ∀ x : integers P.L, g • P.emb x = P.emb x) : g ∈ P.base.range := by
  rw [P.base.mem_range_iff P.base_finite]
  intro x
  have b (y : P.L) (hy : ‖y‖ ≤ 1) :
      g (P.base.emb P.base_finite y) = P.base.emb P.base_finite y := by
    apply (algebraMap _ C).injective
    refine (Cp.smul_algebraMap _ g _).symm.trans ?_
    exact h ⟨y, hy⟩
  rcases le_total ‖x‖ 1 with hx | hx
  · exact b x hx
  · simpa using b x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx)

lemma detect : ∃ D : ℕ, ∀ g : Gp P.p,
    (∀ x : integers P.L, Deep P.p (P.emb x - g • P.emb x) D) → g ∈ P.base.range := by
  by_contra! h
  let t (D : ℕ) :=
    (⋂ x : integers P.L, {g : Gp P.p | Deep P.p (P.emb x - g • P.emb x) D}) ∩
    (P.base.range : Set (Gp P.p))ᶜ
  have cl (D) : IsClosed (t D) := (isClosed_iInter fun x => isClosed_le
    (continuous_const.sub (continuous_id'.smul continuous_const)).norm continuous_const).inter
    (P.base.isOpen_range P.base_finite).isClosed_compl
  have mono (i) : t (i + 1) ⊆ t i := by
    refine Set.inter_subset_inter_left _ (Set.iInter_mono fun x _ hx => ?_)
    exact Deep.mono hx (by simp)
  have ne (i) : (t i).Nonempty := by
    obtain ⟨g, hg, hn⟩ := h i
    exact ⟨g, Set.mem_iInter.mpr hg, hn⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    mono ne (cl _).isCompact cl
  refine (Set.mem_iInter.mp hg 0).2 (P.mem_range fun x => ?_)
  symm
  apply sub_eq_zero.mp
  refine eq_zero_of_forall_deep (p := P.p) fun d => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt d
  exact Deep.mono (Set.mem_iInter.mp (Set.mem_iInter.mp hg n).1 x) hn.le

lemma exists_pole [Monogenic] : ∃ z K, Pole P z K := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Module.finrank ℚ_[P.p] P.img)
    (Fact.out : P.p.Prime).one_lt
  have size : Size P.img k := ⟨inferInstance, hk.le⟩
  obtain ⟨D, hD⟩ := P.detect
  obtain ⟨z, hz⟩ := sharpInt_surjective (P.into π)
  have hz' : z.val.sharp = P.emb (π : P.L) := congrArg Subtype.val hz
  have defz : Defined P.img z.val.sharp := hz' ▸ P.defined _
  refine ⟨z.val, D + k + 2, by omega, ?_, ?_, P.generates hz', ?_⟩
  · rw [Depth, ← Tilt.norm_sharp, hz']
    exact P.into_depth
  · intro i
    apply defz.fixed
    rw [img, P.base.fixingSubgroup_image]
    exact ⟨i, rfl⟩
  intro H j hH y hy hf h
  obtain ⟨hd, u, hu⟩ := P.into_pow
  obtain ⟨r, hr, agree⟩ := pole_rides y hy P.f_pos j hf P.into P.q_eq
    («π» := uniformizerInt P.L) (isUnif_uniformizer _) P.ram hu hd hz h
  obtain ⟨g, hc⟩ := hr.nearest
  have mem : g ∈ P.base.range := by
    apply hD
    intro x
    obtain ⟨a, ha⟩ := sharpInt_surjective (P.into x)
    have ha' : a.val.sharp = P.emb x := congrArg Subtype.val ha
    have d := hc.defined a.prop size (ha' ▸ P.defined x)
    rw [Tilt.sharp_smul, ha'] at d
    have d' : Deep P.p ((y a.val).sharp - P.emb x) H := by
      have hride := hr a
      rw [ha, agree] at hride
      exact cut_eq.mp hride
    exact (d'.symm.mono (by exact_mod_cast show D ≤ H by omega)).trans
      (d.mono (by
        have : (D : ℝ) + k + 2 < H := by exact_mod_cast hH
        linarith))
  obtain ⟨i, rfl⟩ := mem
  refine ⟨i, hc, P.degree (hc.degree hf (by exact_mod_cast show 0 < H by omega)), fun l hl => ?_⟩
  exact hc.tilt hy z.prop size defz (by exact_mod_cast show k + l + 2 ≤ H by omega)

end Spread

public theorem poleAPI [Monogenic] : PoleAPI := fun P => P.exists_pole

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
