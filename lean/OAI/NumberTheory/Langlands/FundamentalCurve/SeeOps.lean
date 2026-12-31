module

public import OAI.NumberTheory.Langlands.FundamentalCurve.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-! # Operations on readings past deletion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading
open CategoryTheory Sites

variable {k : Type} [Field k] {L : Type} [Ring L] [Algebra k L]
variable {B C : CommAlgCat.{0} k} {r : Reading k L B}
variable {U V : SpecOpen B}

lemma Sees.mono (h : r.Sees U) (hle : U ≤ V) : r.Sees V :=
  h.trans (preim_mono _ hle)

variable (h : r.Sees U)

lemma weight_see : (r.see h).weight = r.weight := rfl

lemma eval_see (i x) :
    (r.see h).eval i x = r.localize.eval i (Reg.evalO r.toLocal h x) := rfl

lemma see_inc (i x) : (r.see h).eval i (Reg.inc U x) = r.eval i x := by
  rw [eval_see, ← ConcreteCategory.comp_apply, Reg.inc_evalO]
  exact localize_inc ..

lemma see_comp_inc : (r.see h).comp (Reg.inc U).hom = r := by
  ext
  · rfl
  · exact see_inc ..

lemma see_res (hle : U ≤ V) :
    (r.see h).comp (Reg.resO hle).hom = r.see (h.mono hle) := by
  ext i x
  · rfl
  · rw [comp_eval_apply, eval_see, eval_see]
    change r.localize.eval i (Reg.evalO r.toLocal h (Reg.resO hle x)) = _
    rw [← ConcreteCategory.comp_apply, Reg.resO_evalO]

lemma OK.see {m : Meter k L} [m.Regular] (hr : r.OK m) : (r.see h).OK m :=
  hr.localize.comp _

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

lemma abs_smul_le' {R E : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module R E] [PosSMulMono R E]
    (c : R) (x : E) : |c • x| ≤ |c| • |x| := by
  have h (a : R) (ha : 0 ≤ a) : |a • x| ≤ a • |x| := abs_le'.mpr
    ⟨smul_le_smul_of_nonneg_left (le_abs_self _) ha,
     by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs _) ha⟩
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc]
    exact h c hc
  rw [abs_of_nonpos hc, ← abs_neg (c • x), ← neg_smul]
  exact h _ (neg_nonneg.mpr hc)

namespace Panel.Slim
open CategoryTheory Sites Forms

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k} {F : Panel K b B} {m : Metering K}
variable {U V : SpecOpen B} {D E : Trop k (Reg.O U)} {t u : ℝ}

lemma zero : F.Slim m U 0 0 :=
  fun _ _ => by rw [abs_zero, map_zero]

lemma le (h : F.Slim m U t D) (hE : |E| ≤ |D|) (ht : t ≤ u) : F.Slim m U u E :=
  fun p hp => le_trans (OrderHomClass.monotone _ hE) ((h p hp).trans ht)

lemma mono (h : F.Slim m U t D) (ht : t ≤ u) : F.Slim m U u D :=
  h.le le_rfl ht

lemma neg (h : F.Slim m U t D) : F.Slim m U t (-D) :=
  h.le (abs_neg _).le le_rfl

lemma add (h : F.Slim m U t D) (h' : F.Slim m U u E) :
    F.Slim m U (t+u) (D+E) := by
  intro p hp
  apply le_trans (OrderHomClass.monotone _ (abs_add_le D E))
  rw [map_add]
  exact add_le_add (h p hp) (h' p hp)

lemma sub (h : F.Slim m U t D) (h' : F.Slim m U u E) :
    F.Slim m U (t+u) (D-E) :=
  sub_eq_add_neg D E ▸ h.add h'.neg

lemma smul (h : F.Slim m U t D) (q : ℚ) : F.Slim m U (|(q : ℝ)| * t) (q • D) := by
  intro p hp
  apply le_trans (OrderHomClass.monotone _ (abs_smul_le' q D))
  rw [map_rat_smul, Rat.smul_def, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left (h p hp) (abs_nonneg _)

variable [NeZero n]

lemma res (h : F.Slim m U t D) (v : m.Valid) (hle : V ≤ U) :
    F.Slim m V t (Trop.map (Reg.resO hle).hom D) := by
  have := v.regular
  have := v.transverse
  intro p hp
  rw [← Trop.map_abs, ← ((F.ok v.toValid p).see hp).beta_comp, Reading.see_res]
  exact h p _

lemma of_chart (v : m.Valid) {d : Trop k (K.A b)}
    (h : ∀ p, (K.reading b p).beta m.perp |d| ≤ t) :
    F.Slim m U t (Trop.map (F.cut ≫ Reg.inc U).hom d) := by
  have := v.regular
  have := v.transverse
  intro p hp
  rw [← Trop.map_abs, ← ((F.ok v.toValid p).see hp).beta_comp]
  have hc : ((F.reading p).see hp).comp (F.cut ≫ Reg.inc U).hom = K.reading b p := by
    change (((F.reading p).see hp).comp (Reg.inc U).hom).comp F.cut.hom = _
    rw [Reading.see_comp_inc, F.reading_cut]
  rw [hc]
  exact h p

end Panel.Slim

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
