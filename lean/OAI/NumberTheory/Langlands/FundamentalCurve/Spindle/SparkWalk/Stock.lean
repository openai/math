module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk.Odds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Receipt
import Mathlib.Tactic.LinearCombination

/-!
# From receipts to a walk start
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk

open Filter Topology

variable {B : Bank} {C D : Card}

open Entangle
open scoped Matrix.Norms.Elementwise
variable {κ : ℝ} {s t : Leaf}

lemma g_scale (C : Card) (a : ℝ) (x : Plane) :
    (C.scale a a).avg (fun i => diag ((C.scale a a).g i) x ^ 2) =
    a^2 * C.avg (fun i => diag (C.g i) x ^ 2) := by
  change C.avg (fun i => diag (a • C.g i) x ^ 2) = _
  simp_rw [diag_smul, mul_pow]
  exact avg_mul ..

lemma g_add (hc : C.Legal) (hd : D.Legal) (x : Plane) :
    (C.tree fun _ => D).avg (fun i => diag ((C.tree fun _ => D).g i) x ^ 2) =
    C.avg (fun i => diag (C.g i) x ^ 2) + D.avg (fun i => diag (D.g i) x ^ 2) := by
  rw [tower]
  change C.avg (fun i => D.avg (fun j => diag (C.g i + D.g j) x ^ 2)) = _
  simp only [diag_add, avg_sq hd _ (avg_diag hd.g x), avg_add, avg_const hc]

lemma t_scale (C : Card) (a : ℝ) (x : Plane) :
    (C.scale a a).avg (fun i => diag ((C.scale a a).t i) x ^ 2) =
    a^2 * C.avg (fun i => diag (C.t i) x ^ 2) := by
  change C.avg (fun i => diag (a • C.t i) x ^ 2) = _
  simp_rw [diag_smul, mul_pow]
  exact avg_mul ..

lemma t_add (hc : C.Legal) (hd : D.Legal) (x : Plane) :
    (C.tree fun _ => D).avg (fun i => diag ((C.tree fun _ => D).t i) x ^ 2) =
    C.avg (fun i => diag (C.t i) x ^ 2) + D.avg (fun i => diag (D.t i) x ^ 2) := by
  rw [tower]
  change C.avg (fun i => D.avg (fun j => diag (C.t i + D.t j) x ^ 2)) = _
  simp only [diag_add, avg_sq hd _ (avg_diag hd.t x), avg_add, avg_const hc]

lemma receipt_scale (h : Receipt κ s C D) (a : ℝ) :
    Receipt κ (a^2 • s) (C.scale a a) (D.scale a a) where
  back := back_scale h.back ..
  cross x y := by rw [cross_scale, State.g_scale, Form.smul_app, h.cross, sq]
  det := by rw [dt_scale, State.b_scale, Form.smul_app, h.det, mul_neg]
  e x y := by rw [State.b_scale, Form.smul_app, ← h.e]; rfl
  v0 x := mul_nonneg (sq_nonneg _) (h.v0 x)
  w0 x := mul_nonneg (sq_nonneg _) (h.w0 x)
  v x := by
    rw [State.r_scale, State.b_scale, Form.smul_app]
    change a^2 * C.v x ≤ _
    linear_combination a^2 * h.v x
  w x := by rw [State.r_scale]; exact mul_le_mul_of_nonneg_left (h.w x) (sq_nonneg _)
  g x := by
    rw [State.g_scale, Form.smul_app, g_scale]
    exact mul_le_mul_of_nonneg_left (h.g x) (sq_nonneg _)
  t x := by
    rw [State.g_scale, Form.smul_app, t_scale]
    exact mul_le_mul_of_nonneg_left (h.t x) (sq_nonneg _)
  dg x := by rw [State.w_scale, g_scale]; exact mul_le_mul_of_nonneg_left (h.dg x) (sq_nonneg _)

lemma receipt_add {C' D' : Card} (h : Receipt κ s C D) (k : Receipt κ t C' D')
    (hc : C.Legal) (hd : D.Legal) (hc' : C'.Legal) (hd' : D'.Legal) :
    Receipt κ (s + t) (C.tree fun _ => C') (D.tree fun _ => D') where
  back := back_add h.back k.back hd
  cross x y := by
    rw [cross_tree (fun _ => hc'), avg_const hc, h.cross, k.cross, State.g_add, Form.add_app]
  det := by
    rw [dt_tree (fun _ => hc'), avg_const hc, h.det, k.det, State.b_add, Form.add_app]; ring
  e x y := by simp [State.b_add, Card.tree, avg_const hc, h.e, k.e]
  v0 x := by simpa [Card.tree, avg_const hc] using add_nonneg (h.v0 x) (k.v0 x)
  w0 x := by simpa [Card.tree, avg_const hc] using add_nonneg (h.w0 x) (k.w0 x)
  v x := by
    simp only [Card.tree, avg_const hc, State.r_add, State.b_add, Form.add_app]
    linear_combination h.v x + k.v x
  w x := by
    simp only [Card.tree, avg_const hc, State.r_add]
    exact add_le_add (h.w x) (k.w x)
  g x := by rw [g_add hc hc']; exact add_le_add (h.g x) (k.g x)
  t x := by rw [t_add hc hc']; exact add_le_add (h.t x) (k.t x)
  dg x := by rw [g_add hd hd']; exact add_le_add (h.dg x) (k.dg x)

lemma paid_scale (h : OpenBank B) (hs : s ∈ Paid B κ) {a : ℝ} (ha : 0 ≤ a) :
    a • s ∈ Paid B κ := by
  obtain ⟨X, hX, _, hc, _, hd, r⟩ := hs
  obtain ⟨Y, hY, hy⟩ := h.scale X hX _ _ (Real.sqrt_nonneg a) (Real.sqrt_nonneg a)
  exact ⟨Y, hY, _, hy _ hc, _, hy _ hd, by simpa only [Real.sq_sqrt ha] using receipt_scale r (Real.sqrt a)⟩

lemma paid_add (h : OpenBank B) (hs : s ∈ Paid B κ) (ht : t ∈ Paid B κ) :
    s + t ∈ Paid B κ := by
  obtain ⟨X, hX, _, hc, _, hd, r⟩ := hs
  obtain ⟨Y, hY, _, hc', _, hd', r'⟩ := ht
  obtain ⟨Z, hZ, hz⟩ := h.tree X hX Y hY
  exact ⟨Z, hZ, _, hz _ hc _ (fun _ => hc'), _, hz _ hd _ (fun _ => hd'), receipt_add r r'
    (h.legal X hX _ hc) (h.legal X hX _ hd) (h.legal Y hY _ hc') (h.legal Y hY _ hd')⟩

theorem convex (h : OpenBank B) (κ : ℝ) : Convex ℝ (Paid B κ) :=
  fun _ hs _ ht _ _ ha hb _ => paid_add h (paid_scale h hs ha) (paid_scale h ht hb)

lemma coord_bound (h : C.Legal) {f : C.Ω → Triple} {b : Plane → ℝ}
    (hf : ∀ x, C.avg (fun i => diag (f i) x ^ 2) ≤ b x) (j) :
    C.avg (fun i => f i j ^ 2) ≤ b a0 + b a1 + b (a0-a1) := by
  apply le_trans _ (add_le_add (add_le_add (hf _) (hf _)) (hf _))
  rw [← avg_add, ← avg_add]
  refine avg_mono h fun i => ?_
  have le : f i j ^ 2 ≤ f i 0 ^ 2 + f i 1 ^ 2 + f i 2 ^ 2 := by
    fin_cases j
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    · exact le_add_of_nonneg_left (by positivity)
  apply le.trans
  simp [diag, form, a0, a1]
  linear_combination sq_nonneg (f i 0 + f i 1 + f i 2)

lemma eventual_bound {I : Type} {L : Filter I} {A : I → Card} (h : ∀ i, (A i).Legal)
    (f : ∀ i, (A i).Ω → Triple) {b : I → Plane → ℝ} {c : Plane → ℝ}
    (hb : ∀ x, Tendsto (fun i => b i x) L (𝓝 (c x)))
    (hf : ∀ i x, (A i).avg (fun z => diag (f i z) x ^ 2) ≤ b i x) :
    ∃ M : ℝ, ∀ᶠ i in L, ∀ j, (A i).avg (fun z => f i z j ^ 2) ≤ M := by
  let lim := ((hb a0).add (hb a1)).add (hb (a0-a1))
  exact ⟨_, (lim.eventually_lt_const (lt_add_one _)).mono fun i hi j =>
    (coord_bound (h i) (hf i) j).trans hi.le⟩

theorem start (h : OpenBank B) (hs : Stock B) : Start B := by
  obtain ⟨κ, s, a, ha, k, hs⟩ := hs
  let I := ↥(Paid B κ)
  let L : Filter I := comap Subtype.val (𝓝 s)
  let t : I → Leaf := Subtype.val
  have hl : Tendsto t L (𝓝 s) := tendsto_comap
  have hall (i : I) : ∃ X C D, X ∈ B ∧ C ∈ X ∧ D ∈ X ∧ Receipt κ (t i) C D := by
    obtain ⟨X, hX, c, hc, d, hd, r⟩ := i.property
    exact ⟨X, c, d, hX, hc, hd, r⟩
  choose X A F hX hA hF r using hall

  have hb x y : Tendsto (fun i => (t i).b x y) L (𝓝 (s.b x y)) :=
    Form.tendsto_iff.mp ((State.b_cont.tendsto _).comp hl) x y
  have hg x y : Tendsto (fun i => (t i).g x y) L (𝓝 (s.g x y)) :=
    Form.tendsto_iff.mp ((State.g_cont.tendsto _).comp hl) x y
  have hr x : Tendsto (fun i => (t i).r x) L (𝓝 (s.r x)) :=
    ((State.r_cont x).tendsto _).comp hl
  have hw x : Tendsto (fun i => (t i).w x) L (𝓝 (s.w x)) :=
    ((State.w_cont x).tendsto _).comp hl
  refine ⟨I, L, mem_closure_iff_comap_neBot.mp hs, A, F, a, ha, ?_,
    fun i => ⟨(r i).back, X i, hX i, hA i, hF i⟩, ?_⟩
  · constructor
    · intro x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun i => (r i).v0 x) (fun i => (r i).v x)
      simpa [k.a, k.bAA] using ((hr (aFee x)).const_mul (κ^2)).sub
        ((hb (aFee x) (aFee x)).const_mul (2*κ))
    · intro x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun i => (r i).w0 x) (fun i => (r i).w x)
      simpa [k.b] using hr (bFee x)

    · intro x y
      simpa only [(r _).e, k.bAA] using hb (aFee x) (aFee y)
    · simpa only [(r _).det, k.bBB, neg_zero] using (hb (bFee a0) (bFee a1)).neg
    · intro x y
      simpa only [(r _).cross, k.cross] using hg (aFee x) (bFee y)
  · have la i := h.legal _ (hX i) _ (hA i)
    have lf i := h.legal _ (hX i) _ (hF i)
    obtain ⟨g, hg'⟩ := eventual_bound la (fun i => (A i).g)
      (fun x => hg (aFee x) (aFee x)) (fun i => (r i).g)
    obtain ⟨t', ht'⟩ := eventual_bound la (fun i => (A i).t)
      (fun x => hg (bFee x) (bFee x)) (fun i => (r i).t)
    obtain ⟨d, hd'⟩ := eventual_bound lf (fun i => (F i).g)
      (fun x => hw (aFee x)) (fun i => (r i).dg)
    refine ⟨max g (max t' d), ?_⟩
    filter_upwards [hg', ht', hd'] with i h₁ h₂ h₃ j
    exact ⟨le_max_of_le_left (h₁ j), le_max_of_le_right (le_max_of_le_left (h₂ j)),
      le_max_of_le_right (le_max_of_le_right (h₃ j))⟩
