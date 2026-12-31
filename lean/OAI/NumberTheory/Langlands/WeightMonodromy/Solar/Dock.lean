module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorConnect
public import OAI.NumberTheory.Langlands.Bose.UpgradePair
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
import OAI.NumberTheory.Langlands.Tensor.GaussianBounds

/-!
# Padded connector

Target alphabet A, padding alphabet L, integral observables y,z respectively.
There is one window upgrade at each end. If the upgrade is on y itself, which
we assume fresh-slot, cost is the sum of label costs plus an explicit increment
from the upgrades. Allowing a pad tap at least as high as the base tap body,
we can run the upgrades on y+z instead. Cost then has the same upper bound;
and even each end is unchanged (up to Same) if pad tap covers the whole
upgrade there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Tensor Bose Thread _root_.MeasureTheory

variable {K A L : Type} [Field K] [Fintype A] [Fintype L]

structure Dock (K A L : Type) [Field K] where
  p : Price Space K
  τ : Tariff K
  law : p.MetricLaw τ
  side : τ.side = 0
  b : ℝ
  pos : 0 < b
  T : ℝ
  y : A → K
  z : L → K
  B : Body
  f : ℂ → ℝ
  g : ℂ → ℝ
  q : ℕ
  a : ℝ
  hy : Fresh p τ q (fun _ : Unit => y)
  hz : ∀ l, τ.abs (z l) ≤ 1
  hf : InBand a (q*a) B f
  hg : InBand a (q*a) B g

namespace Dock

variable (d : Dock K A L)

def bare (C : Body) : Sheet Space (A × L → K) :=
  labels d.B.base Prod.fst * labels C.base Prod.snd

def split (C : Body) (f : ℂ → ℝ) : Sheet Space (A × L → K) :=
  outer (labels d.B.base id * window d.b d.B f d.y) (labels C.base id)

def mix (C : Body) (f : ℂ → ℝ) : Sheet Space (A × L → K) :=
  d.bare C * window d.b d.B f (d.y ∘ Prod.fst + d.z ∘ Prod.snd)

def cost (C C' : Body) : EReal :=
  d.p.cost (connect d.T (d.mix C d.f) (d.mix C' d.g))

def labelFee (C C' : Body) : ℝ :=
  meanWidth (d.B.bridge d.B d.T) * Real.log (Nat.card A) +
  meanWidth (C.bridge C' d.T) * Real.log (Nat.card L)

def quote (C C' : Body) : ℝ :=
  d.labelFee C C' +
    ∫ z : Space,
      max (d.f z.snd) (d.T * z.fst + d.g z.snd) -
      max (d.B z.snd) (d.T * z.fst + d.B z.snd)
      ∂(beta d.b)

lemma bare_eq (C : Body) :
    d.bare C = outer (labels d.B.base id) (labels C.base id) := by
  rw [outer_eq_map_mul, bare]
  exact congrArg₂ (· * ·) (labels_precomp d.B.base id Prod.fst).symm
    (labels_precomp C.base id Prod.snd).symm

lemma split_eq (C : Body) (f : ℂ → ℝ) :
    d.split C f = d.bare C * window d.b d.B f (d.y ∘ Prod.fst) := by
  let u : (A → K) →+* (A × L → K) :=
    { toFun := (· ∘ Prod.fst)
      map_zero' := rfl
      map_one' := rfl
      map_add' := by intros; rfl
      map_mul' := by intros; rfl }
  rw [split, bare_eq, outer_eq_map_mul, outer_eq_map_mul]
  change Sheet.map _ u * _ = _
  rw [Sheet.map_mul_hom, map_window, mul_right_comm]
  rfl

lemma same [ChordAPI] [ReadAPI] {C : Body} {f : ℂ → ℝ} (h : InBand d.a (d.q*d.a) d.B f)
    (hf : ∀ z, f z ≤ C z) :
    Same d.p (d.split C f) (d.mix C f) := by
  rw [split_eq]
  apply Same.of_under
  intro s
  have H := ReadAPI.law d.law d.side d.pos s
  have hy : Reads d.p d.b s (d.bare C) (d.y ∘ Prod.fst) (fun z => d.B z.snd) :=
    (H.labels_base_read (H.labels_self _ Prod.fst) _ (fun _ _ => congrArg d.y)
      (fun _ => d.hy.abs_le () _)).right _
  have hz : Reads d.p d.b s (d.bare C) (d.z ∘ Prod.snd) (fun z => C z.snd) :=
    (H.labels_base_read (H.labels_self _ Prod.snd) _ (fun _ _ => congrArg d.z)
      (fun _ => d.hz _)).left _
  exact H.window_add h hy (H.mono hz (H.window_read h hy).pl (fun _ => hf _))

lemma reads [ReadAPI] (s : Back Space K (A × L → K)) {C : Body}
    (h : ∀ z, d.B z ≤ C z) (t : ℝ) :
    Reads d.p d.b s ((d.bare C).place (pt t 0 + ·)) (d.y ∘ Prod.fst + d.z ∘ Prod.snd)
      (fun z => t * z.fst + d.B z.snd) := by
  have H := ReadAPI.law d.law d.side d.pos s
  rw [bare, Sheet.place_mul, jump_labels, jump_labels]
  have hy := H.sites_read (H.labels_self (d.B.sites t) Prod.fst) _
    (fun _ _ => congrArg d.y) (fun _ => d.hy.abs_le () _)

  have hz := H.sites_read (H.labels_self (C.sites t) Prod.snd) _
    (fun _ _ => congrArg d.z) (fun _ => d.hz _)
  exact H.add' (hy.right _) ((H.mono hz hy.pl (fun _ => by gcongr; exact h _)).left _)

variable [FreshWindowAPI]

omit [Fintype A] [Fintype L] in
private lemma cost_labels (I : Type) [Fintype I] [Nonempty I] (C C' : Body) :
    d.p.cost (connect (I := I) d.T (labels C.base id) (labels C'.base id)) =
      ↑(meanWidth (C.bridge C' d.T) * Real.log (Nat.card I)) := by
  rw [connect_eq_map]
  have h : Fresh d.p d.τ 1 (0 : Empty → I → K) := .empty
  simpa using FreshWindowAPI.join d.law d.side d.pos h (B := C) (C := C')
    (f := 0) (g := 0) (fun i => i.elim) d.T

variable [SheetAPI] [Nonempty A] [Nonempty L]

lemma cost_bare (C C' : Body) :
    d.p.cost (connect d.T (d.bare C) (d.bare C')) = d.labelFee C C' := by
  rw [bare_eq, bare_eq, connect_outer, d.law.toLaw.sheet.mul, cost_labels, cost_labels,
    labelFee, EReal.coe_add]

lemma cost_split (C C' : Body) :
    d.p.cost (connect d.T (d.split C d.f) (d.split C' d.g)) = d.quote C C' := by
  have hw := FreshWindowAPI.join d.law d.side d.pos d.hy (f := fun _ => d.f) (g := fun _ => d.g)
    (fun _ => ⟨_, d.hf, d.hg⟩) d.T
  simp only [Fintype.prod_unique, Fintype.sum_unique] at hw
  rw [split, split, connect_outer, d.law.toLaw.sheet.mul, cost_labels, connect_eq_map, hw,
    ← EReal.coe_add, quote, labelFee, add_right_comm]

variable [ChordAPI] [ReadAPI]

lemma cost_le {C C' : Body} (h : ∀ z, d.B z ≤ C z) (h' : ∀ z, d.B z ≤ C' z) :
    d.cost C C' ≤ d.quote C C' := by
  let s : Back Space K (A × L → K) := sumBack
  have H := ReadAPI.law d.law d.side d.pos s
  have e : (pt 0 0 + ·) = id := funext (fun z => zero_add z)
  have hy := d.reads s h 0
  simp only [e, Sheet.place_id, zero_mul, zero_add] at hy
  rw [cost, cost_connect, mix, mix, Sheet.place_mul, mul_mul_mul_comm, quote,
    EReal.coe_add, ← cost_bare, cost_connect]
  exact (H.pay_pair d.hf d.hg (hy.right _) ((d.reads s h' d.T).left _)).le

lemma cost_eq {C C' : Body} (h : ∀ z, d.f z ≤ C z) (h' : ∀ z, d.g z ≤ C' z) :
    d.cost C C' = d.quote C C' := by
  rw [cost, ← cost_split]
  exact (cost_connect_same d.law d.side d.T (d.same d.hf h) (d.same d.hg h')).symm

end Dock


class DockAPI : Prop where
  identity {K A L : Type} [Field K] [Fintype A] [Fintype L] [Nonempty A] [Nonempty L]
      (d : Dock K A L)
      {r r' v : ℝ} (hr : 0 < r) (hr' : 0 < r') (hv : 0 ≤ v) (e : d.B = Body.square r)
      (hf : ∀ z, d.f z ≤ Body.square (r+v) z) (hg : ∀ z, d.g z ≤ Body.square r' z) :
      d.p.cost (connect d.T (d.mix d.B d.f) (d.split (Body.square r') d.g)) =
      d.p.cost (connect d.T (d.split d.B d.f) (d.split (Body.square r') d.g))

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Exact padded bill

In the setting of Dock, change both pad tap anchors in sync. The quote
is affine in this offset; the actual bill convex. As these functions
agree for large offsets, this forces equality also at zero.
-/

open Tensor Bose Thread Analysis.Langlands.Square

namespace Dock

variable {K A L : Type} [Field K] [Fintype A] [Fintype L]

omit [Fintype A] in
lemma slide_labels (f : A → L) {u : ℝ} (hu : 0 < u) :
    labels (K := K) (Body.square u).base f =
      (labels (Body.square 1).base f).place (u • ·) := by
  classical
  rw [place_labels _ _ (smul_right_injective Space hu.ne')]
  congr 1
  simp only [Body.base, Body.sites, Body.square, one_smul,
    Finset.image_insert, Finset.image_image]
  have hz : u • pt 0 0 = pt 0 0 := smul_zero _
  rw [hz]
  congr 2
  funext i
  change pt 0 (u • axis i) = pt (u • (0 : ℝ)) (u • axis i)
  rw [smul_zero]

local notation "half" => (1/2:ℝ)

variable (d : Dock K A L)

lemma blend (f : ℂ → ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    Sheet.Blend half half (d.mix (Body.square u) f) (d.mix (Body.square (u+2*v)) f)
      (d.mix (Body.square (u+v)) f) := by
  have e : half + half = 1 := by norm_num
  refine Sheet.Blend.mul ?_ (.refl e _)
  refine Sheet.Blend.mul (.refl e _) ?_
  rw [slide_labels _ hu, slide_labels _ (show 0 < u + 2*v from by positivity),
    slide_labels _ (show 0 < u + v from by positivity)]
  

  have w : (fun z : Space => (u+v) • z) =
      (fun z => half • u • z + half • (u+2*v) • z) := by
    funext
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  rw [w]
  exact Sheet.Blend.of_place e _ _ _

private lemma tight {x y : EReal} {a b : ℝ}
    (hx : x ≤ ↑a) (hy : y ≤ ↑b)
    (h : ↑((a+b)/2) ≤ (↑half:EReal) * x + (↑half:EReal) * y) : x = ↑a := by
  apply le_antisymm hx
  by_contra! e
  obtain ⟨r, hr, hr'⟩ := EReal.lt_iff_exists_real_btwn.mp e
  have : (↑((a+b)/2) : EReal) ≤ (↑half:EReal) * ↑r + (↑half:EReal) * ↑b := by
    apply h.trans
    gcongr
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at this
  exact (not_lt_of_ge (EReal.coe_le_coe_iff.mp this)) (by
    linarith [EReal.coe_lt_coe_iff.mp hr'])

lemma quote_bias (T : ℝ) {u u' v : ℝ} (hu : 0 < u) (hu' : 0 < u') (hv : 0 ≤ v) (z : Space) :
    suppFun ((Body.square (u+v)).bridge (Body.square (u'+v)) T) z =
      suppFun ((Body.square u).bridge (Body.square u') T) z + v * D z.snd := by
  rw [Body.supp_bridge, Body.supp_bridge, Body.square_apply _ (by positivity),
    Body.square_apply _ (by positivity), Body.square_apply _ hu.le, Body.square_apply _ hu'.le,
    add_mul, add_mul, ← add_assoc, max_add_add_right]

local notation "sq" => Body.square

omit [Fintype A] [Fintype L] in
lemma quote_slide {u u' v : ℝ} (hu : 0 < u) (hu' : 0 < u') (hv : 0 ≤ v) :
    d.quote (sq (u+v)) (sq (u'+v)) =
      (d.quote (sq u) (sq u') + d.quote (sq (u+2*v)) (sq (u'+2*v))) / 2 := by
  have e : meanWidth ((sq (u+v)).bridge (sq (u'+v)) d.T) =
      half * meanWidth ((sq u).bridge (sq u') d.T) +
      half * meanWidth ((sq (u+2*v)).bridge (sq (u'+2*v)) d.T) := by
    apply meanWidth_linear_combo
    intro z
    rw [quote_bias _ hu hu' hv,
      quote_bias _ hu hu' (show 0 ≤ 2*v from by positivity)]
    ring
  unfold quote labelFee
  rw [e]
  ring

variable [Nonempty A] [Nonempty L] [SheetAPI] [FreshWindowAPI] [ChordAPI] [ReadAPI]

lemma exact_slide {u u' v : ℝ} (hu : 0 < u) (hu' : 0 < u') (hv : 0 ≤ v)
    (h : ∀ z, d.B z ≤ sq u z) (h' : ∀ z, d.B z ≤ sq u' z)
    (hf : ∀ z, d.f z ≤ sq (u+v) z) (hg : ∀ z, d.g z ≤ sq (u'+v) z) :
    d.cost (sq u) (sq u') = d.quote (sq u) (sq u') := by

  have mono {r} (hr : 0 < r) (z : ℂ) : sq r z ≤ sq (r+2*v) z := by
    rw [Body.square_apply _ hr.le, Body.square_apply _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (D_nonneg _)
  apply tight (d.cost_le h h') (d.cost_le
    (fun z => (h z).trans (mono hu z)) (fun z => (h' z).trans (mono hu' z)))
  rw [← d.quote_slide hu hu' hv, ← d.cost_eq hf hg]
  exact cost_connect_blend d.law d.side (by norm_num) (by norm_num) (by norm_num) d.T
    (d.blend d.f hu hv) (d.blend d.g hu' hv)

lemma identity {r r' v : ℝ} (hr : 0 < r) (hr' : 0 < r') (hv : 0 ≤ v) (e : d.B = sq r)
    (hf : ∀ z, d.f z ≤ sq (r+v) z) (hg : ∀ z, d.g z ≤ sq r' z) :
    d.p.cost (connect d.T (d.mix d.B d.f) (d.split (sq r') d.g)) =
    d.p.cost (connect d.T (d.split d.B d.f) (d.split (sq r') d.g)) := by
  rw [cost_split, cost_connect_same d.law d.side d.T (.refl _) (d.same d.hg hg), e]
  apply d.exact_slide hr hr' hv (by intro; rw [e]) (fun z => (d.hg.le z).trans (hg z)) hf
  intro z
  apply (hg z).trans
  rw [Body.square_apply _ hr'.le, Body.square_apply _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (D_nonneg _)

end Dock

theorem dock [SheetAPI] [FreshWindowAPI] [ChordAPI] [ReadAPI] : DockAPI where
  identity d := d.identity

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
