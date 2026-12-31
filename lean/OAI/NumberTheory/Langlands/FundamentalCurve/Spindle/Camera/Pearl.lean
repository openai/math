module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Dye

/-!
# Label functions of bounded fourth or second moment
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

def Float (w) (f : a.Payoff w) : Prop :=
  ∃ c : ℝ, ∀ᶠ i in U.f, a.avg w i (f i) ≤ c

lemma avg_mono (i) {f g} (h : f ≤ g) : a.avg w i f ≤ a.avg w i g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (a.mass_nonneg ..)

variable {a}

namespace Float

variable {f g : a.Payoff w}

lemma const (t) : a.Float w (fun _ _ => t) :=
  ⟨t,Eventually.of_forall fun _ => (a.avg_const ..).le⟩

lemma mono (h : a.Float w f) (e : g ≤ f) : a.Float w g :=
  h.imp fun _ u => u.mono fun i hi => (a.avg_mono i (e i)).trans hi

lemma add (h : a.Float w f) (k : a.Float w g) : a.Float w (f + g) := by
  obtain ⟨c,p⟩ := h
  obtain ⟨d,q⟩ := k
  exact ⟨c+d,(p.and q).mono fun _ e => (map_add _ _ _).trans_le (add_le_add e.1 e.2)⟩

lemma mul {t : ℝ} (tp : 0 ≤ t) (h : a.Float w f) : a.Float w (fun i k => t * f i k) := by
  obtain ⟨c,p⟩ := h
  exact ⟨_,p.mono fun _ hi => (a.avg_mul ..).trans_le (mul_le_mul_of_nonneg_left hi tp)⟩


private lemma quad (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4+y^4) := by
  calc
    _ = ((x+y)^2)^2 := by ring
    _ ≤ (2 * (x^2+y^2))^2 := by gcongr; nlinarith [sq_nonneg (x-y)]
    _ ≤ _ := by nlinarith [sq_nonneg (x^2-y^2)]

lemma quart_add (h : a.Float w (fun i j => f i j ^ 4)) (k : a.Float w (fun i j => g i j ^ 4)) :
    a.Float w (fun i j => (f i j + g i j)^4) :=
  ((h.add k).mul (by norm_num : (0:ℝ) ≤ 8)).mono (fun _ _ => quad ..)

lemma sum {ι : Type} [Fintype ι] {f : ι → a.Payoff w} (h : ∀ j, a.Float w (f j)) :
    a.Float w (fun i k => ∑ j, f j i k) := by
  choose c p using h
  exact ⟨∑ j, c j, (eventually_all.mpr p).mono fun i e =>
    (a.avg_sum w i (fun j => f j i)).trans_le (Finset.sum_le_sum fun j _ => e j)⟩

lemma enter (j : w.pos) {f : a.Payoff .leaf} (h : a.Float .leaf f) :
    a.Float w (fun i k => f i (w.axis k j)) :=
  h.imp fun _ p => p.mono fun i hi => (a.avg_one w i j (f i)).trans_le hi

end Float

variable (a w) [TopologicalSpace Λ]

/-- Continuous observable with fourth moment bounded. -/
structure Pearl (f : LeafBox Λ w → ℝ) : Prop where
  cont : Continuous f
  quart : a.Float w (fun i k => f (a.label w i k)^4)

/-- Continuous observable with second moment bounded. -/
structure Glass (f : LeafBox Λ w → ℝ) : Prop where
  cont : Continuous f
  sq : a.Float w (fun i k => f (a.label w i k)^2)

variable {a w} {f g : LeafBox Λ w → ℝ}

lemma Glass.add (h : a.Glass w f) (k : a.Glass w g) :
    a.Glass w (fun x => f x + g x) :=
  ⟨h.cont.add k.cont,
    ((h.sq.add k.sq).mul (by norm_num : (0:ℝ) ≤ 2)).mono (fun i j => by
      simp; nlinarith [sq_nonneg (f (a.label w i j)-g (a.label w i j))])⟩

lemma Glass.mul (t) (h : a.Glass w f) : a.Glass w (fun x => t * f x) :=
  ⟨continuous_const.mul h.cont, (h.sq.mul (sq_nonneg t)).mono (fun _ _ => (mul_pow ..).le)⟩

lemma Glass.sub (h : a.Glass w f) (k : a.Glass w g) :
    a.Glass w (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

namespace Pearl

lemma piece (h : a.Pearl w f) (k : a.Pearl w g) : a.Glass w (fun x => f x * g x) :=
  ⟨h.cont.mul k.cont,(h.quart.add k.quart).mono (fun i j => by
    simp; nlinarith [sq_nonneg (f (a.label w i j)^2-g (a.label w i j)^2)])⟩

lemma sq (h : a.Pearl w f) : a.Glass w (fun x => f x ^ 2) := by
  simpa [pow_two] using h.piece h

lemma const (t) : a.Pearl w (fun _ => t) :=
  ⟨continuous_const,Float.const _⟩

lemma glass (h : a.Pearl w f) : a.Glass w f := by simpa using h.piece (const 1)

lemma add (h : a.Pearl w f) (k : a.Pearl w g) : a.Pearl w (fun x => f x + g x) :=
  ⟨h.cont.add k.cont, Float.quart_add h.quart k.quart⟩

lemma mul (h : a.Pearl w f) (t) : a.Pearl w (fun x => f x * t) :=
  ⟨h.cont.mul continuous_const,
    (h.quart.mul (by positivity : 0 ≤ t ^ 4)).mono (fun _ _ => by rw [mul_pow,mul_comm])⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → LeafBox Λ w → ℝ} (h : ∀ j, a.Pearl w (f j)) :
    a.Pearl w (fun x => ∑ j, f j x) := by
  classical
  suffices u : ∀ s : Finset ι, a.Pearl w (fun x => ∑ j ∈ s, f j x) from u _
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

end Pearl

variable (a w)

lemma pearl_entry (j r) : a.Pearl w (fun x => x.2 j r) := by
  have raw (l) : a.Float .leaf (fun i k => (a.g i k l)^4) := by
    obtain ⟨b,hb⟩ := a.fair.fourth
    exact ⟨b,hb.mono fun i hi => (a.avg_leaf ..).trans_le (hi l)⟩
  refine ⟨by fun_prop, ?_⟩
  have v : a.Float .leaf (fun i k => (a.inkG i k r)^4) := by
    fin_cases r
    · exact Float.quart_add (raw 0) (raw 2)
    · exact Float.quart_add (raw 1) (raw 2)
    · exact raw 2
  exact v.enter j

lemma pearl_g (r) : a.Pearl w (fun x => x.g r) := by
  simp only [LeafBox.g,Finset.sum_apply]
  exact Pearl.sum (fun j => a.pearl_entry w j r)

lemma pearl_print (A) : a.Pearl w (fun x => x.print A) := by
  simp only [LeafBox.print_eq,read3_apply]
  exact Pearl.sum (fun j => (((a.pearl_entry w j 0).mul _).add
    ((a.pearl_entry w j 1).mul _)).add ((a.pearl_entry w j 2).mul _))

lemma pearl_read (Y) : a.Pearl w (fun x => read3 x.g Y) := by
  simp_rw [← LeafBox.repeat_test]; exact a.pearl_print w _

variable [Fintype Λ] [DiscreteTopology Λ]

lemma pearl_tag (b : (w.pos → Λ) → ℝ) : a.Pearl w (fun x => b x.1) := by
  obtain ⟨d,h⟩ := Finite.exists_le (fun j => b j ^ 4)
  exact ⟨continuous_of_discreteTopology.comp continuous_fst,
    (Float.const d).mono (fun _ _ => h _)⟩

lemma pearl_T (τ) (r) : a.Pearl w (fun x => x.T τ r) :=
  a.pearl_tag w (fun ℓ => LeafBox.T τ (w := w) (ℓ,0) r)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
