module
public import OAI.NumberTheory.ShaAV.Metric.Input

/-!
# Weight construction

We correct the naive metric by solving a contraction-type equation for
duplication. For existence we use monotonicity and a complete lattice.
Compatibility of this metric with other operations follows by showing
that the relevant defect takes fourth powers under duplication, while
remaining bounded above and below, hence identically one.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV

private lemma fourth_fix {α : Type*} {C : ℝ} (hC : 1 ≤ C)
    (s : α → α) (d : α → ℝ) (hd : ∀ x, C⁻¹ ≤ d x ∧ d x ≤ C) :
    ∃ f : α → ℝ, (∀ x, C⁻¹ ≤ f x ∧ f x ≤ C) ∧ ∀ x, d x * f x ^ 4 = f (s x) := by
  let I := Set.Icc C⁻¹ C
  have hi (x : I) : C⁻¹ ≤ x.val ∧ x.val ≤ C := x.property
  let F : (α → I) →o (α → I) := {
    toFun := fun f x => ⟨√(√((f (s x)).val / d x)), by
      apply Set.mem_Icc.mpr
      mist only [hC, hi (f (s x)), hd x]⟩
    monotone' := fun _ _ h x =>
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (h (s x)) (by mist only [hC, hd x]))) }
  have : Fact (C⁻¹ ≤ C) := ⟨by mist only [hC]⟩
  let f := OrderHom.lfp F
  refine ⟨fun x => (f x).val, fun x => hi _, fun x => ?_⟩
  have e : √(√((f (s x)).val / d x)) = (f x).val :=
    congrArg Subtype.val (congrFun F.map_lfp x)
  mist only [e, hC, hi (f (s x)), hd x]

private lemma fourth_rigid {α : Type*} (s : α → α) (f : α → ℝ) (B : ℝ)
    (hB : 0 < B) (hb : ∀ x, B⁻¹ ≤ f x ∧ f x ≤ B) (hs : ∀ x, f (s x) = f x ^ 4)
    (x : α) : f x = 1 := by
  have aux (g : α → ℝ) (hu : ∀ x, g x ≤ B) (he : ∀ x, g (s x) = g x ^ 4) :
      g x ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have hi (m : ℕ) : g (s^[m] x) = g x ^ (4 ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', he, ih, ← pow_mul, ← pow_succ]
    apply (hu (s^[n] x)).not_gt
    rw [hi]
    exact hn.trans_le (pow_le_pow_right₀ h.le (Nat.lt_pow_self (by decide : 1 < 4)).le)
  have hf := aux f (fun x => (hb x).2) hs
  have hi : (f x)⁻¹ ≤ 1 := aux (fun x => (f x)⁻¹)
    (fun y => by mist only [hB, hb y]) (fun y => by rw [hs, inv_pow])
  mist only [hf, hi, hB, hb x]

/-- A duplicative metric comparable to the naive one. -/
structure DupWeight (X : AV) (w : World) (C : ℝ) (wt : X → ℝ) : Prop where
  one_le : 1 ≤ C
  bound (x : X) : C⁻¹ ≤ wt x * X.size w x ∧ wt x * X.size w x ≤ C
  dup (x : X) : w.v (X.normer 2 x) * wt x ^ 4 = wt ((2 : ℤ) • x)

variable {X : AV} {w : World} {C : ℝ}

lemma MetricInput.exists_dupWeight (h : X.MetricInput w C) :
    ∃ wt, X.DupWeight w C wt := by
  obtain ⟨f, hb, hf⟩ := fourth_fix h.one_le ((2 : ℤ) • ·) _ h.dupBounds
  refine ⟨fun x => f x / X.size w x, h.one_le, fun x => ?_, fun x => ?_⟩
  · mist only [hb x]
  · have e := hf x
    rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    mist only [e]

namespace DupWeight

variable {wt : X → ℝ} (H : X.DupWeight w C wt)
include H

lemma pos (x : X) : 0 < wt x := by
  mist only [H.one_le, H.bound x]

lemma corr_dup (x : X) :
    X.mulRatio w 2 x * (wt x * X.size w x) ^ 4 =
      wt ((2 : ℤ) • x) * X.size w ((2 : ℤ) • x) := by
  rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl]
  mist only [H.dup x]

lemma const (h : X.MetricInput w C) [Mist.Ultra w.v] {x y : X}
    (hc : X.chord w x y < (C ^ 2)⁻¹) :
    wt x * X.size w x = wt y * X.size w y := by
  let A := {p : X × X // X.gap w p.1 p.2 < C⁻¹}
  let s (p : A) : A :=
    ⟨((2 : ℤ) • p.val.1, (2 : ℤ) • p.val.2),
      (X.gap_zsmul w 2 _ _).trans_lt p.property⟩
  have hxy : X.gap w x y < C⁻¹ := by
    mist only [h.gap_le x y, h.one_le, hc]
  apply (div_eq_one_iff_eq (mul_pos (H.pos y) (X.size_pos ..)).ne').mp
  refine fourth_rigid s
    (fun p => wt p.val.1 * X.size w p.val.1 / (wt p.val.2 * X.size w p.val.2))
    (C ^ 2) (by mist only [h.one_le]) ?_ ?_ ⟨(x,y), hxy⟩
  · rintro ⟨⟨x', y'⟩, -⟩
    simp only
    mist only [H.one_le, H.bound x', H.bound y']
  · rintro ⟨⟨x', y'⟩, hp⟩
    have he := h.const x' y' ((X.chord_le_gap w x' y').trans_lt hp)
    simp only [s]
    mist only [H.corr_dup x', H.corr_dup y', he, h.dupBounds y', h.one_le]

variable [X.Standard]

lemma zero : wt 0 = 1 := by
  have e := H.dup 0
  rw [X.normer_zero, smul_zero] at e
  mist only [e, H.pos 0]

lemma para (h : X.MetricInput w C) (x y : X) :
    w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x+y) * wt (x-y) := by
  apply (div_eq_one_iff_eq (mul_pos (H.pos _) (H.pos _)).ne').mp
  refine fourth_rigid (fun p : X × X => ((2 : ℤ) • p.1, (2 : ℤ) • p.2))
    (fun p => w.v (X.para p.1 p.2) * wt p.1 ^ 2 * wt p.2 ^ 2 /
      (wt (p.1+p.2) * wt (p.1-p.2)))
    (C ^ 7) (by mist only [H.one_le]) ?_ ?_ (x,y)
  · rintro ⟨a, b⟩
    have hb := h.addBounds a b
    unfold addRatio at hb
    simp only
    mist only [hb, H.one_le, H.bound a, H.bound b, H.bound (a+b), H.bound (a-b)]
  · rintro ⟨a, b⟩
    simp only [← smul_add, ← smul_sub]
    have e := congrArg w.v (X.para_zsmul 2 a b)
    rw [show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    mist only [e, H.dup a, H.dup b, H.dup (a+b), H.dup (a-b),
      H.pos ((2 : ℤ) • (a+b)), H.pos ((2 : ℤ) • (a-b))]

lemma normer (h : X.MetricInput w C) (n : ℤ) (x : X) :
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x) := by
  obtain ⟨b, hb, he⟩ := h.mulBounds n
  let d := n.natAbs ^ 2
  apply (div_eq_one_iff_eq (H.pos _).ne').mp
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  refine fourth_rigid ((2 : ℤ) • ·)
    (fun x => w.v (X.normer n x) * wt x ^ d / wt (n • x))
    (b * C ^ d * C) (by positivity) ?_ ?_ x
  · intro y
    specialize he y
    unfold mulRatio at he
    have hl := pow_le_pow_left₀ (inv_nonneg.mpr hC.le) (H.bound y).1 d
    have hu := pow_le_pow_left₀ (mul_pos (H.pos _) (X.size_pos ..)).le (H.bound y).2 d
    rw [inv_pow, mul_pow] at hl
    rw [mul_pow] at hu
    change b⁻¹ ≤ _ / X.size w y ^ d ∧ _ / X.size w y ^ d ≤ b at he
    mist only [he, hb, hl, hu, pow_pos hC d, pow_pos (X.size_pos w y) d,
      hC, H.bound (n • y)]
  · intro y
    have e := congrArg (fun m => w.v (X.normer m y)) (mul_comm n 2)
    simp only [X.normer_mul, show (2 : ℤ).natAbs ^ 2 = 4 from rfl, map_mul, map_pow] at e
    rw [smul_comm n, ← H.dup y, mul_pow, pow_right_comm _ 4 d]
    unfold d
    mist only [e, H.dup (n • y), H.pos ((2 : ℤ) • (n • y))]

end DupWeight

end SAV.AV
