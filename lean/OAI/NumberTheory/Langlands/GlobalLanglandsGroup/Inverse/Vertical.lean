module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Analytic
public import OAI.NumberTheory.Langlands.EulerData.LocalFactorMore
public import OAI.NumberTheory.Langlands.VerticalMore
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Vertical estimates for factors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

noncomputable section

open _root_.NumberField EulerData Filter Set

variable {F : Type} [Field F] [NumberField F]


variable {u v : Set ℝ} {f g : Mer}

/-- Vertical polynomial growth on strips in a region. -/
def VP (u : Set ℝ) (f : Mer) : Prop :=
  ∀ a b, f.IsVerticalPolyOn (u ∩ Icc a b)

lemma VP.of_global (h : f.IsVerticalPoly) : VP u f :=
  fun _ _ => (h _ _).mono inter_subset_right

lemma VP.mono (h : VP v f) (huv : u ⊆ v) : VP u f :=
  fun _ _ => (h _ _).mono (inter_subset_inter_left _ huv)

lemma VP.mul (h : VP u f) (h' : VP u g) : VP u (f * g) :=
  fun _ _ => (h _ _).mul (h' _ _)

lemma VP.prod {ι : Type*} {s : Finset ι} {k : ι → Mer} (h : ∀ i ∈ s, VP u (k i)) :
    VP u (∏ i ∈ s, k i) :=
  fun _ _ => .prod fun i hi => h i hi _ _

lemma VP.union (h : VP u f) (h' : VP v f) : VP (u ∪ v) f := fun a b => by
  rw [union_inter_distrib_right]
  exact (h a b).union (h' a b)

lemma VP.reflect (h : VP v f) (c : ℂ) (hc : MapsTo (c.re - ·) u v) :
    VP u (f.reflect c) := by
  intro a b
  obtain ⟨k, hk⟩ := h (c.re - b) (c.re - a)
  exact ⟨_, hk.reflect _ fun _ ⟨hx, h1, h2⟩ =>
    ⟨hc hx, sub_le_sub_left h2 _, sub_le_sub_left h1 _⟩⟩

lemma On.vp (h : On u f) : VP u f := h.poly

lemma On.mul (h : On u f) (h' : On u g) : On u (f * g) :=
  ⟨fun s hs => mul_mem (h.reg s hs) (h'.reg s hs), h.vp.mul h'.vp⟩

lemma On.mono (h : On v f) (huv : u ⊆ v) : On u f :=
  ⟨fun s hs => h.reg s (huv hs), h.vp.mono huv⟩

lemma On.prod {ι : Type*} {s : Finset ι} {k : ι → Mer} (h : ∀ i ∈ s, On u (k i)) :
    On u (∏ i ∈ s, k i) :=
  ⟨fun _ hz => prod_mem fun i hi => (h i hi).reg _ hz, VP.prod fun i hi => (h i hi).vp⟩

lemma on_const (c : ℂ) : On u (Mer.const c) :=
  ⟨fun _ _ => Mer.const_mem_Reg .., VP.of_global (Mer.isVerticalPoly_const _)⟩

lemma vp_const (c : ℂ) : VP u (Mer.const c) := (on_const c).vp

open MerUnits

/-- Inverse nonarchimedean L-factors. -/
lemma vp_inv_roots {q : ℕ} (hq : 1 < q) (R : Multiset ℂ) :
    Mer.IsVerticalPoly ↑(ofRoots q R)⁻¹ := by
  induction R using Multiset.induction_on with
  | empty =>
    simpa using Mer.isVerticalPoly_one
  | cons a R ih =>
    rw [ofRoots_cons, mul_inv, inv_inv, map_mul]
    refine Mer.IsVerticalPoly.mul ?_ ih
    intro x y
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    refine .of_bounded (C := 1 + ‖a‖ * (q : ℝ) ^ (-x)) ?_
    filter_upwards [verticalEnd_mem (Icc x y)] with z hz
    rw [val_apply, eulerPoly_apply hq]
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    gcongr
    · exact hq'.le
    · exact hz.1

open scoped ComplexConjugate

def GammaRatio : Prop :=
  ∀ w : ℂ, Mer.IsVerticalPoly (↑(Gammaℝ.translate w / Gammaℝ.reflect (1 + conj w)))

lemma GammaRatio.shifts (h : GammaRatio) (R : Multiset ℂ) :
    Mer.IsVerticalPoly (↑(ofShifts R / (ofShifts (R.map conj)).reflect 1)) := by
  induction R using Multiset.induction_on with
  | empty => simpa using Mer.isVerticalPoly_one
  | cons a R ih =>
    rw [ofShifts_cons, Multiset.map_cons, ofShifts_cons, map_mul, reflect_translate,
      mul_div_mul_comm, map_mul]
    exact (h a).mul ih

lemma GammaRatio.infinite (h : GammaRatio) (D : EulerData F) (v : InfinitePlace F) :
    Mer.IsVerticalPoly (↑(D.localInfinite v / (D.bar.localInfinite v).reflect 1)) :=
  h.shifts _

end
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
