module

public import OAI.NumberTheory.Langlands.Probe.Net
public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
public import OAI.NumberTheory.Langlands.DelayDef
import OAI.NumberTheory.Langlands.Price.Rise
import OAI.NumberTheory.Langlands.Price.RiseLinear
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Squeezing frames of a probe net

By multi-affinity, moving just one frame vertically reduces to
linear rise. On the diagonal in several lanes we therefore have
a genuine delayed price (limit from undelayed).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Price Filter Topology

public section

variable {C : TriCat.{0}}

/-- Limit certificate for a squeeze. -/
structure DelayedPrice.Snug (d : DelayedPrice C) (p : ℝ → Price C) : Prop where
  fits ⦃t⦄ : 0 < t → d.Fits (p t)
  mass (X) : Tendsto (fun t => (p t).mass X) (𝓝[>] 0) (𝓝 (d.mass X))
  charge (X) : Tendsto (fun t => (p t).Z X) (𝓝[>] 0) (𝓝 (d.Z X))
  test (a X) : Tendsto (fun t => (p t).r a X) (𝓝[>] 0) (𝓝 (d.r a X))

/-- Cost of one lane. -/
@[expose] def Price.swing (s t : ℝ) : ℝ :=
  Real.arcsin (|s - t| / (s + t)) / Real.pi

lemma Price.swing_lt {s t} (hs : 0 < s) (ht : 0 < t) : swing s t < 1/2 := by
  rw [swing, div_lt_iff₀ Real.pi_pos, one_div_mul_eq_div]
  apply Real.arcsin_lt_pi_div_two.mpr
  rw [div_lt_one (by positivity), abs_lt]
  constructor <;> linarith

end

namespace Price

variable {C : TriCat.{0}} {p : ℝ → Price C}

/-- Reverse scale bound along a vertical line, by the support at the
larger parameter. -/
lemma VerticalLine.mass_ratio {W} (h : VerticalLine p W) {s t}
    (hs : 0 < s) (ht : s ≤ t) (X) :
    (p t).mass X ≤ (t/s) * (p s).mass X := by
  have hp := hs.trans_le ht
  have w := h.bddCharge hp
  have disk : _ ≤ _ := ((p t).bddCharge.sub (w.mul ↑(2*t))).norm_tangent_le (K := 1)
    (fun Y => by rw [one_mul]; exact h.disk hp Y) X
  rw [(p t).bddCharge.tangent_sub (w.mul _), tangent_mul, tangent_Z, one_mul] at disk
  have bound := (Complex.abs_re_le_norm _).trans disk
  rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, abs_le] at bound
  have le : t * ((p t).tangent W X).re ≤ (p t).mass X := by linarith
  have z : (p s).Z = fun Y => (p t).Z Y + ↑(s-t) * W Y := funext (h.charge hp hs)
  have i := (h.disp hp hs).tangent_le le_rfl
    (by rw [z]; exact (p t).bddCharge.add (w.mul _)) X
  rw [z, (p t).bddCharge.tangent_add (w.mul _), tangent_mul, tangent_Z, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at i
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_left i hp.le, mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht)]

/-- Rise and global displacement. -/
structure Tide (p : ℝ → Price C) (k : ℝ) : Prop where
  rise : Rise p k
  disp ⦃s t⦄ : 0 < s → 0 < t → (p s).Disp (p t) k

lemma Tide.exit {k} (h : Tide p k) : ∃ d : DelayedPrice C, d.Snug p := by
  have hd := (eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).mono
    (fun _ ht => h.disp one_pos ht)
  exact ⟨h.rise.delay (p 1) hd, fun _ ht => h.rise.fits _ ht (h.disp one_pos ht),
    h.rise.tendsto_mass _, h.rise.tendsto_Z _, h.rise.tendsto_r _⟩

lemma Tide.diagonal {q : ℝ → ℝ → Price C} {k l}
    (h : ∀ t, 0 < t → Tide (fun s => q s t) k)
    (g : ∀ s, 0 < s → Tide (fun t => q s t) l) :
    Tide (fun t => q t t) (k+l) where
  rise := Rise.diagonal₂ (fun _ ht => (h _ ht).rise) (fun _ hs => (g _ hs).rise)
  disp _ _ hs ht := ((h _ hs).disp hs ht).trans ((g _ ht).disp hs ht)

end Price

namespace Probe.Net

open DG Function

variable {α : Type} {L : α → Dial} {C : Finset α → DGCat.{0}}
  [∀ s, Stable (C s)] (n : Net L C) (P : Val (C ∅))
  {s : Finset α}

public section

/-- Pure imaginary frame. -/
@[expose] def pole (t : ℝ) : ℂ := ⟨0,t⟩

lemma pole_zero : pole 0 = 0 := rfl
lemma pole_one : pole 1 = Complex.I := rfl
lemma continuous_pole : Continuous pole :=
  Complex.continuous_ofReal.mul continuous_const |>.congr
    (show ∀ t : ℝ, (t : ℂ) * Complex.I = pole t from fun _ => by apply Complex.ext <;> simp [pole])

@[expose] def tidePrice (s) (t : ℝ) :=
  (n.price P s (fun _ => pole t)).1

variable [DecidableEq α]

/-- Frames for intermediate squeeze: hold one lane at y. -/
@[expose] def mark (i : α) (y t : ℝ) :=
  update (fun _ => pole t) i (pole y)

lemma mark_mem (i : α) {y t} (hy : 0 < y) (ht : 0 < t) : mark i y t ∈ domain s := by
  intro j _
  unfold mark
  obtain rfl | h := eq_or_ne j i
  · rw [update_self]; exact hy
  · rw [update_of_ne h]; exact ht

@[expose] def marking (s) (i) (y t) := (n.price P s (mark i y t)).1

end

variable [FrontAPI]

section Slice
variable [DecidableEq α]

open Polynomial in
lemma slice {i} (hi : i ∈ s) {z} (hz : z ∈ domain s) :
    IsPolyOn (fun w => (n.price P s (update z i w)).1) uhp 1 := by
  have m : Set.MapsTo (update z i) uhp (domain s) := by
    intro w hw j hj
    obtain rfl | h := eq_or_ne j i
    · rwa [update_self]
    · rw [update_of_ne h]
      exact hz _ hj
  let f (w) := n.lin s (update z i w) P.1.Z
  refine ⟨fun X => Polynomial.C (f 0 X) + Polynomial.X * Polynomial.C (f 1 X - f 0 X),
    (n.price_cont P s).comp ?_ m, ?_, ?_⟩
  · exact (show Continuous (update z i) from continuous_const.update i continuous_id).continuousOn
  · intro w hw X
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C, n.charge P (m hw)]
    exact (n.affine P.1.isCharge z hi w X).symm
  · intro X
    exact (natDegree_add_le ..).trans
      (max_le (by simp) (natDegree_mul_le.trans (by simp)))

variable [LinearDisk]

public lemma marking_step {i} (hi : i ∈ s) {t} (ht : 0 < t)
    {a b} (ha : 0 < a) (hab : a ≤ b) :
    (n.marking P s i a t).Disp (n.marking P s i b t) (swing a b) ∧
    (∀ X, (n.marking P s i a t).mass X ≤ (n.marking P s i b t).mass X) ∧
    (∀ X, (n.marking P s i b t).mass X ≤ (b/a) * (n.marking P s i a t).mass X) := by
  have h := slice n P hi (z := fun _ => pole t) (fun _ _ => ht)
  obtain ⟨_,l⟩ := verticalLine_linear h 0
  exact ⟨LinearDisk.disp h (z := pole a) (w := pole b) ha (ha.trans_le hab) rfl,
    l.mono ha hab, l.mass_ratio ha hab⟩

def pour (r : Finset α) (z : α → ℂ) (t : ℝ) :=
  fun i => if i ∈ r then pole t else z i

omit [FrontAPI] [LinearDisk] in
lemma pour_mem {z : α → ℂ} (hz : z ∈ domain s) (r : Finset α) {t : ℝ} (ht : 0 < t) :
    pour r z t ∈ domain s := by
  intro i hi
  unfold pour
  split
  · exact ht
  · exact hz i hi

lemma diagonal {r} (hr : r ⊆ s) {z} (hz : z ∈ domain s) :
    Tide (fun t => (n.price P s (pour r z t)).1) (2*r.card) := by
  induction r using Finset.induction_on generalizing z with
  | empty =>
    rw [show pour ∅ z = fun _ => z by funext t i; simp [pour],
      Finset.card_empty, Nat.cast_zero, mul_zero]
    exact ⟨Rise.const _,fun _ _ _ _ => Disp.refl _⟩
  | @insert i r e ih =>
    have he : i ∈ s := hr (Finset.mem_insert_self _ _)
    let q (a b : ℝ) := (n.price P s (update (pour r z a) i (pole b))).1
    rw [show pour (insert i r) z = fun t => update (pour r z t) i (pole t) from by
      funext t j
      obtain rfl | h := eq_or_ne j i
      · simp [pour]
      · rw [update_of_ne h]
        simp [pour, h],
      Finset.card_insert_of_notMem e, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine Tide.diagonal (q := q) ?_ ?_
    · intro b hb
      have w : update z i (pole b) ∈ domain s := by
        intro j hj
        obtain rfl | h := eq_or_ne j i
        · rw [update_self]; exact hb
        · rw [update_of_ne h]; exact hz _ hj
      have g := ih (Finset.Subset.trans (Finset.subset_insert _ _) hr) w
      rw [show pour r (update z i (pole b)) = fun t => update (pour r z t) i (pole b) from by
        funext t j
        obtain rfl | h := eq_or_ne j i
        · simp [pour, e]
        · simp only [pour, update_of_ne h]] at g
      exact g
    · intro a ha
      obtain ⟨_,l⟩ := verticalLine_linear (slice n P he (pour_mem hz r ha)) 0
      exact ⟨l.rise,fun _ _ hs ht => (l.disp hs ht).mono (by norm_num)⟩

lemma exit_gen {r} (hr : r ⊆ s) {z} (hz : z ∈ domain s)
    (f : ℝ → α → ℂ) (e : ∀ t i, i ∈ s → pour r z t i = f t i) :
    ∃ d : DelayedPrice (C s).triCat, d.Snug (fun t => (n.price P s (f t)).1) := by
  have h := diagonal n P hr hz
  have g (t) (ht : 0 < t) : (n.price P s (pour r z t)).1 = (n.price P s (f t)).1 :=
    congrArg _ (n.price_congr P (pour_mem hz r ht) (e _))
  refine Tide.exit ⟨h.rise.congr g, ?_⟩
  intro a b ha hb
  rw [← g _ ha, ← g _ hb]
  exact h.disp ha hb

public lemma marking_exit (s i) {y} (hy : 0 < y) :
    ∃ d : DelayedPrice (C s).triCat, d.Snug (n.marking P s i y) := by
  refine exit_gen n P (Finset.erase_subset i s)
    (z := fun _ => pole y) (fun _ _ => hy) (mark i y) ?_
  intro t j hj
  obtain rfl | h := eq_or_ne j i
  · simp [pour, mark]
  · simp [pour, mark, h, hj]

end Slice

public section

lemma tide_exit [LinearDisk] (s) : ∃ d : DelayedPrice (C s).triCat, d.Snug (n.tidePrice P s) := by
  classical
  refine exit_gen n P (r := s) (z := fun _ => pole 1) (fun _ h => h)
    (fun _ _ => (show (0:ℝ) < 1 from one_pos)) (fun t _ => pole t) ?_
  intro t j hj
  simp [pour, hj]

lemma lin_tide {W} (hw : IsCharge W) (s X) :
    Tendsto (fun t => n.lin s (fun _ => pole t) W X) (𝓝[>] 0) (𝓝 (n.lin s 0 W X)) := by
  exact ((n.lin_cont hw s X).comp (continuous_pi (fun _ => continuous_pole))).continuousWithinAt

variable {n P} {d : DelayedPrice (C s).triCat}

lemma tide_charge (h : d.Snug (n.tidePrice P s)) (X) :
    d.Z X = n.lin s 0 P.1.Z X := by
  refine tendsto_nhds_unique (h.charge X) ((n.lin_tide P.1.isCharge s X).congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  dsimp only [tidePrice]
  rw [n.charge P (fun _ _ => ht)]

lemma tide_contract (h : d.Snug (n.tidePrice P s))
    {W} (c : IsCharge W) {k} (hk : 0 ≤ k) (b : ∀ X, ‖W X‖ ≤ k * P.1.mass X) (X) :
    ‖n.lin s 0 W X‖ ≤ k * d.mass X := by
  refine le_of_tendsto_of_tendsto (n.lin_tide c s X).norm ((h.mass X).const_mul k) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact n.contract P c hk b (fun _ _ => ht) X

open scoped ComplexConjugate

variable (n)

lemma lin_real {W} (h : IsCharge W) (r : ∀ X, (W X).im = 0) (s) {z : α → ℂ}
    (hz : ∀ i, (z i).im = 0) (X) : (n.lin s z W X).im = 0 := by
  have j := n.bar h s z
  rw [show (fun i => conj (z i)) = z from
      funext fun i => Complex.conj_eq_iff_im.mpr (hz i),
    show (fun X => conj (W X)) = W from
      funext fun X => Complex.conj_eq_iff_im.mpr (r X)] at j
  exact Complex.conj_eq_iff_im.mp (congrFun j.symm X)

variable [DecidableEq α]

lemma marking_lin {W} (h : IsCharge W) (r : ∀ X, (W X).im = 0) {i} (hi : i ∈ s) (X) :
    ∃ b : ℝ, ∀ y, n.lin s (mark i y 0) W X = ⟨(n.lin s 0 W X).re, y*b⟩ := by
  let a := n.lin s 0 W X
  let b := n.lin s (update 0 i 1) W X - a
  have ia : a.im = 0 := n.lin_real h r s (fun _ => rfl) X
  have ib : b.im = 0 := by
    unfold b; rw [Complex.sub_im, ia, sub_zero]
    refine n.lin_real h r s ?_ X
    intro j
    by_cases g : j = i <;> simp [g]
  refine ⟨b.re,fun y => ?_⟩
  change n.lin s (update 0 i (pole y)) W X = ⟨a.re,_⟩
  rw [n.affine h _ hi, show update (0 : α → ℂ) i (0:ℂ) = 0 from update_eq_self _ _]
  change a + pole y * b = _
  apply Complex.ext <;> simp [pole, ia, ib]

variable {n}

lemma marking_charge {i y} (hy : 0 < y) (h : d.Snug (n.marking P s i y)) (X) :
    d.Z X = n.lin s (mark i y 0) P.1.Z X := by
  have c : Continuous (mark i y) :=
    (continuous_pi fun _ => continuous_pole).update i continuous_const
  refine tendsto_nhds_unique (h.charge X)
    ((((n.lin_cont P.1.isCharge s X).comp c).tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  dsimp only [marking, Function.comp_apply]
  rw [n.charge P (mark_mem i hy ht)]

end
end Probe.Net
end OAI.NumberTheory.Langlands
