module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Planar covers for finite chaining
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Breaker

abbrev Slots (j : ℕ) := Fin ((2^j)^16)
abbrev Boxes (d j : ℕ) := Fin d → Slots j × Slots j

private lemma intervals (j : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ f : ℝ → Slots j, ∀ x y : ℝ, |x| ≤ D → |y| ≤ D → f x = f y →
      |x-y| ≤ 4*D / (2^j)^16 := by
  let M := (2^j)^16
  let c := 4*D / ((M:ℕ):ℝ)
  have c0 : 0 < c := by unfold c M; positivity
  let z x := (x+D)/c
  let f (x : ℝ) : Fin M := Fin.ofNat M ⌊z x⌋₊
  have box (x) (hx : |x| ≤ D) : x+D ∈ Set.Icc ((f x).val * c) (((f x).val+1) * c) := by
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    have zn : 0 ≤ z x := div_nonneg (by linarith) c0.le
    have zl : z x < (M:ℝ) := by
      rw [show z x = _ from rfl, div_lt_iff₀ c0]
      unfold c M
      field_simp
      linarith
    have v : (f x).val = ⌊z x⌋₊ :=
      Nat.mod_eq_of_lt ((Nat.floor_lt zn).mpr zl)
    rw [v]
    exact ⟨(le_div_iff₀ c0).mp (Nat.floor_le zn),
      (div_le_iff₀ c0).mp (Nat.lt_floor_add_one _).le⟩
  refine ⟨f,fun x y hx hy e => ?_⟩
  have bx := box x hx
  rw [e] at bx
  have by' := box y hy
  rw [show 4*D / (2^j)^16 = c by simp [c,M], abs_le]
  constructor <;> linarith [bx.1,bx.2,by'.1,by'.2]

private lemma squares (j : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ f : ℂ → Slots j × Slots j, ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D → f x = f y →
      ‖x-y‖ ≤ 8*D / (2^j)^16 := by
  obtain ⟨f,h⟩ := intervals j hD
  refine ⟨fun x => (f x.re, f x.im), fun x y hx hy e => ?_⟩
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  refine (Complex.norm_le_abs_re_add_abs_im ..).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  grw [h _ _ ((Complex.abs_re_le_norm _).trans hx) ((Complex.abs_re_le_norm _).trans hy) e₁,
    h _ _ ((Complex.abs_im_le_norm _).trans hx) ((Complex.abs_im_le_norm _).trans hy) e₂]
  exact le_of_eq (by ring)

variable {s : Shoal} {J : Type} {d : ℕ}

lemma net [Nonempty J] (pos : J → Fin d → ℂ) (hs : 0 < s.m)
    (near : ∀ x y a, dist (pos x a) (pos y a) ≤ 2000/s.m) (j : ℕ) :
    ∃ rep : Boxes d j → J, ∀ x, ∃ i, ∀ a, dist (pos (rep i) a) (pos x a) ≤ span s j := by
  obtain ⟨z⟩ := ‹Nonempty J›
  let w x a := pos x a - pos z a
  have hw x a : ‖w x a‖ ≤ 2000/s.m := by rw [show w x a = _ from rfl, ← dist_eq_norm]; exact near x z a
  obtain ⟨f,h⟩ := squares j (D := 2000/s.m) (by positivity)
  let g (x : J) : Boxes d j := fun a => f (w x a)
  refine ⟨Function.invFun g, fun x => ⟨g x, fun a => ?_⟩⟩
  set y := Function.invFun g (g x)
  have e : g y = g x := Function.invFun_eq (by exact ⟨x,rfl⟩)
  rw [dist_eq_norm, show pos y a - pos x a = w y a - w x a by unfold w; abel]
  refine (h _ _ (hw y a) (hw x a) (congrFun e a)).trans ?_
  unfold span; exact le_of_eq (by ring)

lemma boxes_start (d) : Subsingleton (Boxes d 0) := by
  change Subsingleton (Fin d → Fin 1 × Fin 1)
  infer_instance

lemma last_span (hs : 0 < s.m) (k : ℕ) :
    2^k * span s (k+1) < 1 := by
  growth unfold [span] [hs]

lemma Budget.count {b} (h : Budget s b d) (j : ℕ) :
    Fintype.card (Boxes d (j+1)) * cost b j ≤ strike b j := by
  simp only [Boxes, Slots, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  growth unfold [cost,strike] [h.big,h.few]

end Breaker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
