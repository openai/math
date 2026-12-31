module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Stencil
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor.Osc

/-!
Pair the geometric stencil with the sensor and run the binary-tree estimate.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Tiles Angular FundamentalCurve Shutter Real

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K} {c : Backdrop T}
    [HaveStabilizers]
    {h : q ≤ c.q} {X : Shape c.sky} {P M J : ℝ} (p : Stencil h X P M J)
    {W : ℝ} {S : Static} {F : Surface c.sky S} (hf : F.SlotLaw) (s : Station h F X M W)

include hf

omit [B.Valid] [T.Valid] [HaveStabilizers] in
private theorem initial_loss (A : Alphabet) :
    defect ((p.stamps.part {none}).cut (⊤ : (F.slot X).Cut A))
      ((p.stamps.part {none}ᶜ).cut ⊤) ≤ J := by
  rw [defect, ← sup_cut _ _ hf, ← p.stamps.union, Finset.union_compl,
    Stamps.univ, top_cut hf, charge_scalar hf _ p.regular (p.reg _),
    charge_scalar hf _ p.regular (p.reg _), charge, Fee.bill_top,
    hf.fee_total p.regular, EReal.toReal_coe]
  exact le_trans (le_of_eq (by unfold overhead; ring)) p.initial

private theorem grows :
    s.sensor.Tree p.stamps Finset.univ (⌈2*M⌉₊ + 1) (J+W) := by
  let u : Finset (Option (Fin p.n)) := {none}
  let pot (v) := s.pot (p.stamps.part v)
  have card : uᶜ.card ≤ 2 ^ ⌈2*M⌉₊ := by
    have e : uᶜ.card = p.n := by simp [u, Finset.card_compl]
    have hl : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    rw [e]
    have ht : M ≤ ⌈2*M⌉₊ * Real.log 2 := by
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ⌈2*M⌉₊), Nat.le_ceil (2*M)]
    have hz := p.size.trans (exp_le_exp.mpr ht)
    rw [exp_nat_mul, exp_log (by norm_num)] at hz
    exact_mod_cast hz
  have tree : s.sensor.Tree p.stamps uᶜ ⌈2*M⌉₊ (pot uᶜ) := by
    refine Sensor.balanced pot (fun v _ => s.nn _) ?_ _ card
    intro v hv w hw hd
    dsimp only [pot]
    rw [p.stamps.union]
    refine s.covers (p.stamps.disjoint hd) (p.sep ?_ ?_ hd) (p.reg _) (p.reg _) ?_
    · exact fun h => Finset.mem_compl.mp (hv h) (by simp [u])
    · exact fun h => Finset.mem_compl.mp (hw h) (by simp [u])
    · rw [← p.stamps.union]
      exact p.reg _
  rw [← Finset.union_compl u]
  refine .graft (.leaf (by simp [u]) (le_refl 0)) tree disjoint_compl_right ?_
  intro A
  rw [zero_add, add_comm J, Sensor.rest]
  exact add_le_add (s.bound _) ((sub_le_self _
    (MeasureTheory.integral_nonneg (s.responds.nn _ _))).trans (initial_loss p hf A))

omit hf

omit [HaveStabilizers] in
private theorem cost {P M J W R η e : ℝ} {m : ℕ}
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (hP : 1 ≤ P) (hM : P ≤ M)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (he : 256*(J+W)*(M/P)^2 ≤ e) (hm : 4 ≤ m) :
    2 * (R * (J + W) + ((⌈2*M⌉₊+1:ℕ):ℝ) * (M*W) *
      (P^2 * (4*η + R * exp (-P)) + R / P^2)) ≤ e * (R + P ^ m * η) := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hm' : 0 < M := hp.trans_le hM
  have he' : P^4 * exp (-P) ≤ 24 := by
    have h := Real.pow_div_factorial_le_exp P hp.le 4
    norm_num [Nat.factorial] at h
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith only [h]
  let V := (J+W)*(M/P)^2
  have hv : 0 ≤ V := by unfold V; positivity
  have hv₁ : J+W ≤ V := le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ ((one_le_div hp).mpr hM))
  have hn : ((⌈2*M⌉₊+1:ℕ):ℝ) ≤ 4*M := by
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*M by positivity),hP,hM]
  have hw : W ≤ J+W := le_add_of_nonneg_left hJ
  calc
    _ ≤ 2 * (R * V + 4*M * (M*(J+W)) * (P^2 * (4*η + R * exp (-P)) + R / P^2)) := by
      gcongr
    _ = V * ((10 + 8 * (P^4*exp (-P))) * R + 32 * (P^4*η)) := by
      unfold V; field_simp; ring
    _ ≤ V * (256*R + 256*(P^m*η)) := by
      gcongr
      · linarith only [he']
      · norm_num
    _ = (256*(J+W)*(M/P)^2) * (R + P^m*η) := by unfold V; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

include p hf s

/-- The fee estimate of the zones criterion. -/
public theorem Stencil.pays {m : ℕ} {e : ℝ}
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (hP : 1 ≤ P) (hM : P ≤ M)
    (he : 256*(J+W)*(M/P)^2 ≤ e) (hm : 4 ≤ m) :
    (zones h P).Pays F X P m e := by
  refine ⟨p.stamps.pixel X, none, p.tiny, ?_, ?_⟩
  · intro i hi
    refine ⟨{z | X.thick z ≠ 0 ∧ p.stamps.tag z = i}, ?_, ?_⟩
    · rintro z ⟨hz,hzi⟩ w ⟨-,hwi⟩
      exact p.close hz (hzi.symm ▸ hi) (hzi.trans hwi.symm)
    · intro z hz
      refine ⟨?_, p.stamps.pixels X i z hz⟩
      intro eq
      exact hz (by simp [Stamps.pixel, eq])
  intro A R η hR hη x hx g _ horb
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hm' := hp.trans_le hM
  exact ((grows p hf s).pay_toll s.responds (by positivity) hf p.regular p.reg x g hx hR
    (U := 4*η + R*exp (-P)) (by positivity) (pow_pos hp 2)
    (fun e => horb _ (s.walks e))).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (cost hJ hW hP hM hR hη he hm)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
