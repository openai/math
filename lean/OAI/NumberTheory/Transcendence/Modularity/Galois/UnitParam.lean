module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Art
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Structure of local units and generators of local abelianization
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity
open Arith Arith.Local Multiplicative Topology
namespace UnitParam

variable (p : Nat.Primes)

@[expose] public def level := if p.val = 2 then 2 else 1

public abbrev Torsion := (ZMod (p.val ^ level p))ˣ

@[expose] public def red : ℤ_[p]ˣ →* Torsion p :=
  Units.map (PadicInt.toZModPow (level p)).toMonoidHom

public lemma continuous_red : Continuous (red p) :=
  Units.continuous_map (PadicInt.continuous_toZModPow _)

private lemma level_pos : level p ≠ 0 := by unfold level; split <;> omega

private def u : ℤ_[p]ˣ →* ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp (Units.coeHom _)

private def step : ℚ_[p] := (p.val : ℚ_[p]) ^ level p

open PadicComplex

private lemma size : ‖step p‖ < expRadius p := by
  rw [step, norm_pow, Padic.norm_p, ← expRadius_pow, ← pow_mul]
  nth_rw 2 [← pow_one (expRadius p)]
  apply pow_lt_pow_right_of_lt_one₀ (expRadius_pos _) (expRadius_lt_one _)
  unfold level
  have := p.2.two_le
  split <;> omega

private lemma step_ne : step p ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)

private lemma red_eq_one (x : ℤ_[p]ˣ) :
    red p x = 1 ↔ ‖u p x - 1‖ ≤ ‖step p‖ := by
  rw [Units.ext_iff, step, norm_pow, Padic.norm_p, Units.val_one,
    ← map_one (PadicInt.toZModPow (p := p) (level p))]
  exact PadicInt.toZModPow_eq_iff_norm _ _ _

private lemma norm_log_small (x : ℤ_[p]ˣ) (h : red p x = 1) :
    ‖Padic.log (u p x)‖ = ‖u p x - 1‖ :=
  LogTheory.norm_log (Padic.isLog _) (((red_eq_one p x).mp h).trans_lt (size p))

public lemma red_surjective : Function.Surjective (red p) := by
  intro t
  have ht : IsUnit (t.val.val : ℤ_[p]) := by
    apply PadicInt.isUnit_iff.mpr
    change ‖((t.val.val : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact (ZMod.val_coe_unit_coprime t).symm.of_dvd_left (dvd_pow_self _ (level_pos p))
  refine ⟨ht.unit, Units.ext ?_⟩
  simp [red]

public lemma card_torsion :
    Nat.card (Torsion p) = if p.val = 2 then 2 else p.val - 1 := by
  unfold Torsion level
  split
  next he =>
    rw [he, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  next he =>
    rw [ite_eq_right he, pow_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime p.2]

private lemma neg_generator (he : p.val = 2) (t : Torsion p) :
    t ∈ Subgroup.zpowers (-1 : Torsion p) := by
  apply mem_zpowers_of_prime_card (p := 2) ((card_torsion p).trans (ite_eq_left he))
  clear t
  unfold Torsion level
  rw [he]
  decide

private lemma log_neg_one : Padic.log (u p (-1)) = 0 := by
  have h := Padic.log_pow (u p (-1)) 2
  rw [← map_pow, neg_one_sq, map_one, Padic.log_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

private lemma u_ne (x : ℤ_[p]ˣ) : u p x ≠ 0 := (unitIn p x).ne_zero

private lemma norm_log_le (x : ℤ_[p]ˣ) : ‖Padic.log (u p x)‖ ≤ ‖step p‖ := by
  have H (y : ℤ_[p]ˣ) (hy : red p y = 1) : ‖Padic.log (u p y)‖ ≤ ‖step p‖ := by
    rw [norm_log_small p _ hy]
    exact (red_eq_one ..).mp hy
  by_cases he : p.val = 2
  · obtain ⟨n, hn⟩ := neg_generator p he (red p x)⁻¹
    have he' : red p (-1) = -1 := Units.ext (by simp [red])
    change (-1)^n = ((red p) x)⁻¹ at hn
    have h := H (x * (-1)^n) (by rw [map_mul, map_zpow, he', hn, mul_inv_cancel])
    rw [map_mul, Padic.log_mul (u_ne _ _) (u_ne _ _)] at h
    have : u p ((-1)^n) = (u p (-1))^n :=
      (congrArg Units.val (map_zpow (unitIn p) _ _)).trans (Units.val_zpow_eq_zpow_val ..)
    rwa [this, Padic.log_zpow, log_neg_one, mul_zero, add_zero] at h
  · have hu : ‖((Nat.card (Torsion p) : ℕ) : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, card_torsion, ite_eq_right he, p.2.coprime_iff_not_dvd]
      have := p.2.two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h := H (x ^ Nat.card (Torsion p)) (by rw [map_pow, pow_card_eq_one'])
    rwa [map_pow, Padic.log_pow, norm_mul, hu, one_mul] at h

set_option backward.isDefEq.respectTransparency false in
public def log : ℤ_[p]ˣ →* Multiplicative ℤ_[p] where
  toFun x := ofAdd ⟨Padic.log (u p x) / step p, by
    rw [norm_div]
    exact div_le_one_of_le₀ (norm_log_le _ _) (norm_nonneg _)⟩
  map_one' := by
    apply toAdd.injective
    apply Subtype.ext
    simp [Padic.log_one]
  map_mul' x y := by
    apply toAdd.injective
    apply Subtype.ext
    simp [Padic.log_mul (u_ne _ _) (u_ne _ _), add_div]

private lemma log_mul_step (x : ℤ_[p]ˣ) :
    ((log p x).toAdd : ℚ_[p]) * step p = Padic.log (u p x) :=
  div_mul_cancel₀ _ (step_ne _)

public lemma continuous_log : Continuous (log p) := by
  have hc : Continuous (u p) := Units.continuous_val.comp (continuous_unitIn p)
  have ht : Continuous (fun x ↦ Padic.log (u p x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (LogTheory.continuousAt_log (Padic.isLog _) (u_ne _ _)).comp (hc.continuousAt)
  exact (ht.div_const _).subtype_mk _

private lemma log_red (a : Multiplicative ℤ_[p]) :
    ∃ x, red p x = 1 ∧ log p x = a := by
  let z := (a.toAdd : ℚ_[p]) * step p
  have hz : ‖z‖ ≤ ‖step p‖ := by
    rw [show z = _ from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) a.toAdd.prop
  have he := LogTheory.norm_exp_sub_one (hz.trans_lt (size p))
  have hn : ‖NormedSpace.exp z‖ = 1 :=
    LogTheory.close_norm (he.trans_lt (hz.trans_lt ((size p).trans (expRadius_lt_one p))))
  let y : ℤ_[p] := ⟨NormedSpace.exp z, hn.le⟩
  have hu : IsUnit y := PadicInt.isUnit_iff.mpr hn
  refine ⟨hu.unit, (red_eq_one _ _).mpr (he.le.trans hz), toAdd.injective (Subtype.ext ?_)⟩
  apply mul_right_cancel₀ (step_ne p)
  rw [log_mul_step]
  exact LogTheory.log_exp (Padic.isLog _) (hz.trans_lt (size p))

public abbrev Coordinates := Torsion p × Multiplicative ℤ_[p]

private def equiv' : ℤ_[p]ˣ ≃* Coordinates p :=
  MulEquiv.ofBijective ((red p).prod (log p)) (by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro x hx
      have h1 : red p x = 1 := congrArg Prod.fst hx
      have h2 : log p x = 1 := congrArg Prod.snd hx
      have hz := norm_log_small p x h1
      rw [← log_mul_step, h2] at hz
      refine unitIn_injective p (Units.ext ?_)
      rw [map_one]
      change u p x = 1
      simpa [sub_eq_zero] using hz.symm
    · rintro ⟨t, a⟩
      obtain ⟨x, rfl⟩ := red_surjective p t
      obtain ⟨y, hy, he⟩ := log_red p ((log p x)⁻¹ * a)
      exact ⟨x*y, Prod.ext (show red p _ = _ by rw [map_mul, hy, mul_one])
        (show log p _ = _ by rw [map_mul, he, mul_inv_cancel_left])⟩)

public def equiv : ℤ_[p]ˣ ≃ₜ* Coordinates p :=
  let hc : Continuous (equiv' p) := (continuous_red p).prodMk (continuous_log p)
  { equiv' p with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := (equiv' p).toEquiv) hc).symm.continuous }

public lemma equiv_apply (x : ℤ_[p]ˣ) : equiv p x = (red p x, log p x) := by rfl

private lemma exists_generator :
    ∃ t : Torsion p, (∀ y, y ∈ Subgroup.zpowers t) ∧ (p.val = 2 → t = -1) := by
  by_cases he : p.val = 2
  · exact ⟨-1, neg_generator p he, fun _ ↦ rfl⟩
  · have : IsCyclic (Torsion p) := by
      unfold Torsion level
      rw [ite_eq_right he, pow_one]
      infer_instance
    obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := Torsion p)
    exact ⟨t, ht, fun e ↦ (he e).elim⟩

public def generator : Torsion p := (exists_generator p).choose

public lemma generator_spec (t : Torsion p) : t ∈ Subgroup.zpowers (generator p) :=
  (exists_generator p).choose_spec.1 t

public lemma generator_two (h : p.val = 2) : generator p = -1 :=
  (exists_generator p).choose_spec.2 h

public lemma log_neg : log p (-1) = 1 := by
  apply toAdd.injective
  apply Subtype.ext
  apply mul_right_cancel₀ (step_ne p)
  rw [log_mul_step, log_neg_one]
  simp

end UnitParam

@[expose] public section
namespace AbGen

open UnitParam
variable (p : Nat.Primes)

abbrev M := if p.val = 2 then 2 else p.val - 1

def bUnit : ℤ_[p]ˣ := (equiv p).symm (1, ofAdd 1)
def cUnit : ℤ_[p]ˣ := (equiv p).symm (generator p, 1)

/-- Local generators beyond Frob. -/
def b : GQp p := art p (unitIn p (bUnit p)⁻¹)
def c : GQp p := art p (unitIn p (cUnit p)⁻¹)

lemma c_two (h : p.val = 2) : c p = art p (-1) := by
  have : cUnit p = -1 := by
    apply (equiv p).injective
    rw [cUnit, ContinuousMulEquiv.apply_symm_apply, equiv_apply, generator_two p h, log_neg]
    simp [red]
  rw [c, this]
  simp [unitIn]

lemma abCoord_b : abCoord p (b p) = (1, bUnit p) := by
  rw [b, abCoord_art, abArt_unitIn, inv_inv]

lemma abCoord_c : abCoord p (c p) = (1, cUnit p) := by
  rw [c, abCoord_art, abArt_unitIn, inv_inv]

lemma c_pow_mem [LocalKW] : c p ^ M p ∈ (commutator (GQp p)).topologicalClosure := by
  rw [← ker_abCoord, MonoidHom.mem_ker, map_pow, abCoord_c]
  have : generator p ^ M p = 1 := by rw [M, ← card_torsion, pow_card_eq_one']
  rw [cUnit, Prod.pow_mk, ← map_pow, Prod.pow_mk, this, one_pow, one_pow, Prod.mk_one_one, map_one]
  rfl

def unram : GQp p →* Multiplicative ℤ_[p] :=
  ((ZHat.proj p).toAddMonoidHom.toMultiplicative).comp (absDegree p)

def ram : GQp p →* Multiplicative ℤ_[p] := (log p).comp (cyc p)

lemma continuous_unram : Continuous (unram p) :=
  (continuous_apply p).comp (continuous_absDegree p)

lemma continuous_ram : Continuous (ram p) :=
  (continuous_log p).comp (continuous_cyc p)

lemma unram_Frob : unram p (Frob p) = ofAdd 1 := by
  rw [unram, MonoidHom.comp_apply, absDegree_Frob]
  rfl

lemma unram_b : unram p (b p) = 1 := by
  have : absDegree p (b p) = 1 := congrArg Prod.fst (abCoord_b p)
  simp [unram, this]

lemma ram_Frob : ram p (Frob p) = 1 := by simp [ram, cyc_Frob]

lemma ram_b : ram p (b p) = ofAdd 1 := by
  rw [ram, MonoidHom.comp_apply, show cyc p _ = _ from congrArg Prod.snd (abCoord_b p)]
  have h := (equiv p).apply_symm_apply (1, ofAdd 1)
  rw [equiv_apply] at h
  exact congrArg Prod.snd h

lemma generate [LocalKW] (H : Subgroup (GQp p)) (hc : IsClosed (H : Set (GQp p)))
    (hcom : commutator (GQp p) ≤ H) (ha : Frob p ∈ H) (hb : b p ∈ H) (hd : c p ∈ H) :
    H = ⊤ := by
  let K := H.map (abCoord p)
  have hk : IsClosed (K : Set (AbCoords p)) :=
    (hc.isCompact.image (continuous_abCoord p)).isClosed
  have hK1 (n : ZHat) : (ofAdd n, 1) ∈ K := by
    refine ZHat.denseRange_natCast.induction_on n
      (show IsClosed {z : ZHat | (ofAdd z, 1) ∈ K} from
        hk.preimage (continuous_id.prodMk continuous_const)) ?_
    intro k
    exact ⟨_, H.pow_mem ha k, by rw [map_pow, abCoord_Frob]; simp [← ofAdd_nsmul]⟩
  have hK2 (z : ℤ_[p]) : (1, (equiv p).symm (1, ofAdd z)) ∈ K := by
    refine PadicInt.denseRange_natCast.induction_on z (hk.preimage (continuous_const.prodMk
      ((equiv p).symm.continuous.comp (continuous_const.prodMk continuous_id)))) ?_
    intro k
    refine ⟨_, H.pow_mem hb k, ?_⟩
    rw [map_pow, abCoord_b, Prod.pow_mk, bUnit, ← map_pow, Prod.pow_mk]
    simp [← ofAdd_nsmul]
  have hK3 (t : Torsion p) : (1, (equiv p).symm (t, 1)) ∈ K := by
    obtain ⟨j, rfl⟩ := generator_spec p t
    refine ⟨_, H.zpow_mem hd j, ?_⟩
    rw [map_zpow, abCoord_c, Prod.pow_mk, cUnit, ← map_zpow, Prod.pow_mk, one_zpow, one_zpow]
  have hall (x : AbCoords p) : x ∈ K := by
    obtain ⟨n, u⟩ := x
    obtain ⟨⟨t, z⟩, rfl⟩ := (equiv p).symm.surjective u
    simpa only [ofAdd_toAdd, Prod.mk_mul_mk, ← map_mul, one_mul, mul_one] using
      K.mul_mem (hK1 n.toAdd) (K.mul_mem (hK3 t) (hK2 z.toAdd))
  have hker : (abCoord p).ker ≤ H :=
    (ker_abCoord p).trans_le (Subgroup.topologicalClosure_minimal _ hcom hc)
  refine top_unique fun g _ ↦ ?_
  obtain ⟨h, hh, he⟩ := hall (abCoord p g)
  have : h⁻¹ * g ∈ H := hker (by simp [he])
  simpa using H.mul_mem hh this

end AbGen
end
end OAI.NumberTheory.Transcendence.Modularity
