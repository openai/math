module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms

/-!
# Real structure on adelic forms
-/

@[expose] public section
noncomputable section

open Matrix UpperHalfPlane ModularForm
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.Modularity.A

open MixedTate.Modular

abbrev JQ : G := G2.a ℚ (-1)

@[simp] theorem JQ_mul : JQ*JQ = 1 := by rw [JQ, ← map_mul]; simp

theorem JQ_real : toReal JQ = J := by
  ext i j; rw [toReal_apply]; fin_cases i <;> fin_cases j <;> simp [JQ]

theorem slash_JQ (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] JQ) z = conj (f (J • z)) := by
  rw [slash_rat, JQ_real, slash_apply]; simp

theorem adj_JQ : (adj JQ).val = -JQ.val := by
  rw [val_adj, adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [JQ]

theorem adj_JQ_conj (g : G) : adj (JQ * g * JQ) = JQ * adj g * JQ := by
  apply Units.ext
  simp only [adj_mul, Units.val_mul, adj_JQ, neg_mul, mul_neg, neg_neg, mul_assoc]

variable {k : ℕ}

theorem IsForm.bar {f} (hf : IsForm k f) :
    IsForm k (fun g => (f (GLAd.rat JQ * g)) ∣[(k:ℤ)] JQ) := by
  refine ⟨fun _ => (hf.isGlobal _).slash _, ?_,
    (hf.smooth.comp_continuous (continuous_const.mul continuous_id)).comp
      (· ∣[(k:ℤ)] JQ)⟩
  intro γ g
  let γ' : GLQr := ⟨JQ * γ.val * JQ, by
    change 0 < _root_.Units.val (JQ * γ.val * JQ).det
    simpa [JQ] using (show 0 < γ.val.det.val from γ.property)⟩
  have e : GLAd.rat JQ * (GLQr.ad γ * g) = GLQr.ad γ' * (GLAd.rat JQ * g) := by
    rw [GLQr.ad_eq, GLQr.ad_eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    simp only [γ', mul_assoc, JQ_mul, mul_one]
  rw [e, hf.slash, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
  simp only [γ', adj_JQ_conj]
  simp only [mul_assoc, JQ_mul, mul_one]

def bar : rep k →ₗ⋆[ℂ] rep k where
  toFun f := ⟨_,(form f).bar⟩
  map_add' f h := Subtype.ext (funext fun _ => SlashAction.add_slash ..)
  map_smul' c f := Subtype.ext (funext fun g => funext fun z => by
    change ((c • f.val (GLAd.rat JQ * g)) ∣[(k:ℤ)] JQ) z =
      conj c * (f.val _ ∣[(k:ℤ)] JQ) z
    rw [slash_JQ, slash_JQ, Pi.smul_apply, smul_eq_mul, map_mul])

theorem bar_val (f : rep k) (g : GLAd) (z : ℍ) :
    (bar f).val g z = conj (f.val (GLAd.rat JQ * g) (J • z)) := slash_JQ ..

theorem bar_ρ (f : rep k) (g : GLAd) : bar ((rep k).ρ g f) = (rep k).ρ g (bar f) := by
  refine Subtype.ext (funext fun x => funext fun z => ?_)
  rw [bar_val, val_ρ, val_ρ, bar_val, mul_assoc]

@[simp] theorem bar_bar (f : rep k) : bar (bar f) = f := by
  refine Subtype.ext (funext fun g => funext fun z => ?_)
  rw [bar_val, bar_val, starRingEnd_self_apply, ← mul_assoc, ← map_mul,
    JQ_mul, map_one, one_mul, ← mul_smul, ← sq, J_sq, one_smul]

end OAI.NumberTheory.Transcendence.Modularity.A
