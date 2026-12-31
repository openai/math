module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Archimedean tilt certificate

A stamp records that two sheets are the same entries, only rescored,
with an upper bound on the sum of seminorms charged by score change.
The bound is ordinary (not logarithmic) and on a *common enumeration*.
All sum conditions are finitary. Used internally to certify detectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Tensor Real

/-- Every finite subtotal is bounded. -/
def Tabs {ι : Type} (f : ι → ℝ) (x : ℝ) : Prop :=
  ∀ s : Finset ι, (∑ i ∈ s, f i) ≤ x

namespace Tabs
variable {ι κ : Type} {f : ι → ℝ} {x y : ℝ}

lemma nonneg (h : Tabs f x) : 0 ≤ x := by simpa using h ∅

lemma mono (h : Tabs f x) {g} (hle : ∀ i, g i ≤ f i) : Tabs g x :=
  fun s => (Finset.sum_le_sum (fun i _ => hle i)).trans (h s)

lemma trans (h : Tabs f x) (hle : x ≤ y) : Tabs f y := fun s => (h s).trans hle

lemma scale (h : Tabs f x) {c} (hc : 0 ≤ c) :
    Tabs (fun i => c * f i) (c * x) := by
  intro s
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h s) hc

lemma mul (h : Tabs f x) {c} (hc : 0 ≤ c) :
    Tabs (fun i => f i * c) (x * c) := by
  intro s
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h s) hc

lemma off {t : Finset ι} (hf : ∀ i, 0 ≤ f i) (ht : ∀ i ∉ t, f i = 0) :
    Tabs f (∑ i ∈ t, f i) := by
  classical
  intro s
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := t))
    (fun i _ _ => hf i)).trans ?_
  exact (Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht i hi)).symm.le

lemma finite [Fintype ι] (hf : ∀ i, 0 ≤ f i) : Tabs f (∑ i, f i) := off hf (by simp)

lemma fiber (h : Tabs f x) {g : ι × κ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (hf : ∀ i, Tabs (fun k => g (i,k)) (f i)) :
    Tabs g x := by
  classical
  intro s
  let a := s.image Prod.fst
  let b := s.image Prod.snd
  have hsub : s ⊆ a ×ˢ b := fun _ hp => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p)).trans ?_
  rw [Finset.sum_product]
  exact (Finset.sum_le_sum (fun i _ => hf i b)).trans (h a)

lemma prod {g : κ → ℝ} (h : Tabs f x) (j : Tabs g y)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ k, 0 ≤ g k) :
    Tabs (fun p : ι × κ => f p.1 * g p.2) (x * y) :=
  (h.mul j.nonneg).fiber (fun _ => mul_nonneg (hf _) (hg _)) (fun i => j.scale (hf i))

end Tabs

variable {X A B D : Type}

/-- Ratio for a charge parameter and two formats on the same index type. -/
def ink {ι : Type} (r : ℝ) (f g : SFormat X ι) (i : ι) :=
  exp (r * (g.score i - f.score i))

lemma ink_pos {ι : Type} (r : ℝ) (f g : SFormat X ι) (i : ι) : 0 < ink r f g i := exp_pos _

lemma ink_prod {ι κ : Type} (r : ℝ) (f g : SFormat X ι) (f' g' : SFormat X κ) (i : ι) (j : κ) :
    ink r (f.prod f') (g.prod g') (i,j) = ink r f g i * ink r f' g' j := by
  unfold ink
  rw [← exp_add, SFormat.prod_score, SFormat.prod_score]
  congr 1
  ring

inductive Stamp (r : ℝ) (m : A → ℝ) : Sheet X A → Sheet X A → ℝ → Prop
  | mk {ι : Type} [Countable ι] {f g : SFormat X ι} {v : ι → A} {x : ℝ}
      (fmt : f.fmt = g.fmt)
      (bound : Tabs (fun i => m (v i) * ink r f g i) x) :
      Stamp r m (.mk f v) (.mk g v) x

namespace Stamp
variable {r x y : ℝ} {m : A → ℝ} {u v : Sheet X A}

lemma trans (h : Stamp r m u v x) (hle : x ≤ y) : Stamp r m u v y := by
  cases h with
  | mk h1 h2 => exact .mk h1 (h2.trans hle)

lemma nonneg (h : Stamp r m u v x) : 0 ≤ x := by
  cases h with
  | mk _ h2 => exact h2.nonneg

lemma support (h : Stamp r m u v x) : u.support = v.support := by
  cases h with
  | mk he _ => simp [he]

lemma values (h : Stamp r m u v x) : u.values = v.values := by
  cases h with
  | mk => simp

lemma diagonal {ι : Type} [Fintype ι] (f : SFormat X ι) (a : ι → A)
    (nn : ∀ i, 0 ≤ m (a i)) :
    Stamp r m (.mk f a) (.mk f a) (∑ i, m (a i)) :=
  .mk rfl (by simpa [ink] using Tabs.finite nn)

lemma singleton (a : A) (hn : 0 ≤ m a) :
    Stamp r m (.singleton a : Sheet X A) (.singleton a) (m a) := by
  simpa [Sheet.singleton] using
    (diagonal (r := r) (.triv (X := X)) (fun _ : Unit => a) (fun _ => hn))

lemma place {Y} (h : Stamp r m u v x) (j : X → Y) :
    Stamp r m (u.place j) (v.place j) x := by
  cases h with
  | mk he h =>
    rw [Sheet.place_mk, Sheet.place_mk]
    exact .mk (by simp [he]) h

lemma shift (h : Stamp r m u v x) (s t : ℝ) :
    Stamp r m (u.shift s) (v.shift t) (x * exp (r * (t-s))) := by
  cases h with
  | mk he h =>
    rw [Sheet.shift_mk, Sheet.shift_mk]
    refine .mk he ((h.mul (exp_pos _).le).mono (fun i => le_of_eq ?_))
    unfold ink
    rw [mul_assoc, ← exp_add, SFormat.shift_score, SFormat.shift_score]
    congr 2
    ring

lemma move (h : Stamp r m u v x) (s : ℝ) :
    Stamp r m (u.shift s) (v.shift s) x := by simpa using h.shift s s

variable {n : B → ℝ}

lemma map (h : Stamp r m u v x) {j : A → B} (hle : ∀ a, n (j a) ≤ m a) :
    Stamp r n (u.map j) (v.map j) x := by
  cases h with
  | mk he h =>
    rw [Sheet.map_mk, Sheet.map_mk]
    exact .mk he (h.mono (fun _ =>
      mul_le_mul_of_nonneg_right (hle _) (ink_pos ..).le))

lemma zip {q : D → ℝ} {u' v' : Sheet X B} {j : A → B → D}
    (h : Stamp r m u v x) (h' : Stamp r n u' v' y)
    (nn : ∀ a, 0 ≤ m a) (nn' : ∀ b, 0 ≤ n b)
    (hle : ∀ a b, q (j a b) ≤ m a * n b) :
    Stamp r q (u.zipWith u' j) (v.zipWith v' j) (x*y) := by
  cases h with | mk he h =>
  cases h' with | mk he' h' =>
  rw [Sheet.zipWith_mk, Sheet.zipWith_mk]
  refine .mk (by simp [he, he']) <|
    (h.prod h' (fun _ => mul_nonneg (nn _) (ink_pos ..).le)
      (fun _ => mul_nonneg (nn' _) (ink_pos ..).le)).mono ?_
  rintro ⟨i,j⟩
  refine (mul_le_mul_of_nonneg_right (hle ..) (ink_pos ..).le).trans ?_
  rw [ink_prod, mul_mul_mul_comm]

lemma mul [CommRing A] {u' v' : Sheet X A} {m : RingSeminorm A}
    (h : Stamp r m u v x) (h' : Stamp r m u' v' y) :
    Stamp r m (u*u') (v*v') (x*y) :=
  h.zip h' (apply_nonneg m) (apply_nonneg m) (map_mul_le_mul m)

lemma one [CommRing A] {m : RingSeminorm A} (h : m 1 ≤ 1) :
    Stamp r m (1 : Sheet X A) 1 1 :=
  (singleton _ (apply_nonneg m _)).trans h

/-- Fan: sample an index and emit corresponding coefficient. -/
lemma fan {κ : Type} [Countable κ] {f g : SFormat X κ} {j : A → κ → B}
    (h : Stamp r m u v x) (fmt : f.fmt = g.fmt) (nn : ∀ b, 0 ≤ n b)
    (hfan : ∀ a, Tabs (fun k => n (j a k) * ink r f g k) (m a)) :
    Stamp r n (u.zipWith (.mk f id) j) (v.zipWith (.mk g id) j) x := by
  cases h with
  | @mk ι _ f₀ g₀ w _ he h =>
    rw [Sheet.zipWith_mk, Sheet.zipWith_mk]
    refine .mk (by simp [fmt, he]) (h.fiber
      (fun _ => mul_nonneg (nn _) (ink_pos ..).le) (fun i => ?_))
    refine ((hfan _).mul (ink_pos ..).le).mono (fun k => ?_)
    rw [ink_prod, mul_comm (ink r f₀ _ _), ← mul_assoc]
    exact le_rfl

end Stamp
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
