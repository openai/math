module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Posting
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CrossSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FitsTuple

/-!
# Labeled rails; contact price formula for aligned legs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.Finset ArithmeticIntersections Price
open scoped Classical

/-- A leaf in a bill. Label and weight, plus fee. -/
structure Leaf (F : GField) (Z : Type) where
  x : ℝ
  g : F.G
  amp : ℝ
  tag : Z
  fee : ℝ

/-- Curvature factor for a log-width `l`. -/
def ratio (l : ℝ) := (Real.exp l - 1) / l

lemma ratio_ge {l : ℝ} (hp : 0 < l) : 1 ≤ ratio l := by
  unfold ratio
  rw [one_le_div hp]
  linarith [Real.add_one_le_exp l]

variable {F : GField} {Z I J : Type}

namespace Leaf

variable (c : Leaf F Z)

def point : TimeGroup F.G := (.ofAdd c.x, c.g)
def rod (p : Nat.Primes) := c.amp * scale p c.x
def leg (l z : ℝ) := Price.leg c.x l c.g (c.amp*z)

def d (v : FinPlace F) (a b : Leaf F Z) := contact v a.point b.point

@[simp] lemma d_self (v : FinPlace F) : d v c c = 0 :=
  contact_self ..

lemma leg_mono (l : ℝ) (h : 0 ≤ c.amp) : Monotone (c.leg l) :=
  fun _ _ h' => Price.leg_mono _ _ _ (mul_le_mul_of_nonneg_left h' h)



lemma leg_mass {l z} (hl : 0 ≤ l) (ha : 0 ≤ c.amp) (hz : 0 ≤ z) :
    (c.leg l z).mass = grain F l * (c.amp*z) := by
  rw [leg, mass_leg _ _ hl (mul_nonneg ha hz), F.card_G, mul_comm, grain]

end Leaf

lemma leg_moment (g : F.G) (x : ℝ) {l y} (hl : 0 < l) (hy : 0 ≤ y) :
    (leg x l g y).moment = grain F l * ratio l * Real.exp x * y := by
  rw [moment_leg x g hl.le hy,F.card_G,Real.exp_add,grain,ratio,
    div_mul_eq_mul_div, mul_div_cancel₀ _ hl.ne']
  ring

namespace Leaf

variable (v : FinPlace F) (c : I → Leaf F Z)

structure Combed (l : ℝ) : Prop where
  len : 0 < l
  short : l ≤ logPrime v.p
  pos i : 0 < (c i).amp
  step i j : ∃ k : ℤ, (c j).x = (c i).x + k * logPrime v.p
  inj i j : (c i).x = (c j).x → (c i).g = (c j).g → i = j

variable {v c} {l : ℝ} (h : Combed v c l)
include h

lemma Combed.restrict {r : J → I} (hr : Function.Injective r) :
    Combed v (fun j => c (r j)) l :=
  ⟨h.len,h.short,fun _ => h.pos _, fun _ _ => h.step _ _, fun _ _ e g =>
    hr (h.inj _ _ e g)⟩

lemma Combed.disjoint {i j} (hij : i ≠ j) (s t : ℝ) :
    Disjoint ((c i).leg l s) ((c j).leg l t) := by
  obtain ⟨k,e⟩ := h.step i j
  rw [disjoint_iff,leg,leg,e]
  apply aligned_leg_inf h.short
  exact or_iff_not_imp_left.mpr fun he g =>
    hij (h.inj i j (by simpa [not_not.mp he] using e.symm) g)

lemma Combed.overlap (i j : I) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    overlap v ((c i).leg l s) ((c j).leg l t) =
      grain F l * ratio l *
        (d v (c i) (c j) * ((c i).amp*s) * ((c j).amp*t)) := by
  obtain ⟨k,e⟩ := h.step i j
  have he : d v (c i) (c j) = Real.exp (c i).x * coeff v k (c i).g (c j).g :=
    contact_eq e
  rw [he,leg,leg,e,overlap_leg h.short _ _ _ (mul_nonneg (h.pos j).le ht),
    leg_moment _ _ h.len (mul_nonneg (h.pos i).le hs)]
  ring

lemma Combed.cost [Fintype I] (hv : OverlapRules v)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    2 * crossSum v (fun i => (c i).leg l (s i)) =
      grain F l * ratio l *
        ∑ i, ∑ j, d v (c i) (c j) * ((c i).amp*s i) * ((c j).amp*s j) := by
  rw [hv.crossSum_of_diag_zero, mul_div_cancel₀ _ (by norm_num)]
  · simp_rw [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.overlap i j (hs i) (hs j)
  · intro i
    simp [h.overlap i i (hs i) (hs i)]

omit h


variable (v c) [Fintype I]

def capacity (Q : ℝ) := (∑ i, (c i).amp) * Q

structure Fits (l Q w : ℝ) : Prop extends Combed v c l where
  nn : 0 ≤ Q
  wide : grain F l * capacity c Q < w

variable {v c} {Q w : ℝ} (hf : Fits v c l Q w)
include hf

lemma Fits.width : 0 ≤ ∑ i, (c i).amp :=
  sum_nonneg fun i _ => (hf.pos i).le

lemma Fits.cap : 0 ≤ capacity c Q := mul_nonneg hf.width hf.nn

lemma Fits.one (i : I) : (c i).amp * Q ≤ capacity c Q :=
  mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => (hf.pos j).le) (mem_univ i)) hf.nn

lemma Fits.tuple : FitsTuple w (fun i => (c i).leg l Q) := by
  refine .of_disjoint (fun i j e => hf.disjoint e Q Q) ?_
  refine Eq.trans_le ?_ hf.wide.le
  rw [capacity, sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => (c i).leg_mass hf.len.le (hf.pos i).le hf.nn

lemma Fits.tuple_le (s : I → ℝ) (hs : ∀ i, s i ≤ Q) :
    FitsTuple w (fun i => (c i).leg l (s i)) :=
  hf.tuple.mono fun i => (c i).leg_mono _ (hf.pos i).le (hs i)

lemma Fits.restrict [Fintype J] {r : J → I} (hr : Function.Injective r) :
    Fits v (fun j => c (r j)) l Q w := by
  refine ⟨hf.toCombed.restrict hr, hf.nn,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ hf.nn) (grain_pos F hf.len).le) hf.wide⟩
  calc _ = ∑ i ∈ univ.image r, (c i).amp := (sum_image hr.injOn).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hf.pos i).le)

lemma Fits.packet (g : I → J) [DecidableEq J] (j : J) :
    Fits v (packets g j c) l Q w := hf.restrict Subtype.val_injective

omit hf

variable (v c)

def entries (i : I) : Entry where
  amp := (c i).amp
  rod := (c i).rod v.p
  fee := (c i).fee
  depth := ∑ j, d v (c i) (c j) * (c j).amp

lemma sound : Entry.Sound (entries v c) (fun i j => d v (c i) (c j)) :=
  fun _ => rfl

lemma packets_entries [Fintype J] [DecidableEq J] (g : I → J)
    (hd : ∀ i j, g i ≠ g j → d v (c i) (c j) = 0) (j : J) :
    packets g j (entries v c) = entries v (packets g j c) := by
  funext i
  have he := (sound v c).restrict g hd j i
  unfold packets entries at *
  exact congrArg (fun y => Entry.mk _ _ y _) he


end Leaf

structure Rates.Tuned (p : Rates) (F : GField) (l : ℝ) : Prop extends p.Ok where
  width : p.u = grain F l
  curvature : p.ρ = ratio l

namespace Leaf

variable [Fintype I] {v : FinPlace F} {c : I → Leaf F Z} {l : ℝ}

lemma Combed.scalar (h : Combed v c l) (hv : OverlapRules v) {p : Rates}
    (hp : p.Tuned F l) {θ} (ht : 0 ≤ θ) :
    ∑ i, (entries v c i).scalar p θ =
      2 * crossSum v (fun i => (c i).leg l θ) := by
  rw [h.cost hv _ (fun _ => ht),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Entry.scalar,entries,hp.width,hp.curvature,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

end Leaf
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
