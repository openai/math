module

public import OAI.Yamabe.TorusCap.LowModes.Labels

namespace OAI

/-!
# Signs for soft-mode displacement

For the complex transverse and matter coordinates (not the axial slot):
across one closed chamber, the acceptance decision for any soft coordinate
is consistent: moving the reference in the chamber either shifts the Hessian
eigenvalue to the prescribed sign, or preserves both softness and the decision.

For an eigenvalue label (weight or root), divide the Hessian eigenvalue
shift by the constant (4π): it is just the label's evaluation at the
difference of turns. The chamber specifies an interval `[k,k+1]` for the
label's evaluation at each reference. Softness corresponds to endpoints;
we accept at `k` and reject at `k+1`.
-/

noncomputable section

namespace Yamabe.TorusCap.LowModes.Signs
open Yamabe.Monopole Chambers Filter Topology

private theorem eventually_eval (r : TorusAngles) (f : TorusAngles →L[ℝ] ℝ) :
    ∀ᶠ t in 𝓝 r, (∃ n : ℤ, f t = n) ↔ ((∃ n : ℤ, f r = n) ∧ f (t - r) = 0) := by
  have h : IsClosed (Int.cast '' {n : ℤ | (n : ℝ) ≠ f r} : Set ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have hr : f r ∉ Int.cast '' {n : ℤ | (n : ℝ) ≠ f r} :=
    fun ⟨_,hn,he⟩ => hn he
  filter_upwards [f.continuous.continuousAt (h.isOpen_compl.mem_nhds hr)] with t ht
  rw [map_sub, sub_eq_zero]
  constructor
  · rintro ⟨n,hn⟩
    have he : ↑n = f r := by
      by_contra hne
      exact ht ⟨n,hne,hn.symm⟩
    exact ⟨⟨n, he.symm⟩, hn.trans he⟩
  · rintro ⟨hr',he⟩
    rwa [he]

public theorem eventually_axes (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ a : Axis, a ∈ axes t ↔ a ∈ axes r ∧ a.eval (t - r) = 0 := by
  simp only [eventually_all, mem_axes_eval]
  exact fun a => eventually_eval r a.eval

public theorem eventually_res (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ j : Weight, j ∈ t.res ↔ j ∈ r.res ∧ j.eval (t - r) = 0 := by
  simp only [eventually_all, TorusAngles.mem_res]
  exact fun j => eventually_eval r j.eval

private theorem endpoint {x : ℝ} {k : ℤ} (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1))
    (hr : ∃ n : ℤ, x = n) : x = k ∨ x = (k : ℝ) + 1 := by
  obtain ⟨n,rfl⟩ := hr
  have h₁ : k ≤ n := by exact_mod_cast hx.1
  have h₂ : n ≤ k+1 := by exact_mod_cast hx.2
  exact_mod_cast (show n = k ∨ n = k+1 from by omega)

private theorem displacement {x y : ℝ} {k : ℤ}
    (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) (hr : ∃ n : ℤ, x = n)
    (hy : y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    x = (k : ℝ) + 1 ↔ y - x < 0 ∨ (y - x = 0 ∧ y = (k : ℝ) + 1) := by
  rcases endpoint hx hr with rfl|rfl
  · refine iff_of_false (by linarith) (not_or.mpr ?_)
    exact ⟨by linarith [hy.1], fun ⟨h,h'⟩ => by linarith⟩
  · refine iff_of_true rfl ?_
    rcases hy.2.lt_or_eq with h|h
    · exact Or.inl (sub_neg.mpr h)
    · exact Or.inr ⟨sub_eq_zero.mpr h,h⟩

private def bottom : Axis → ℤ
| .inl (_,h) => ![0,0,-1] h
| .inr _ => 0

private theorem axis_bounds {t : TorusAngles} (ht : t ∈ alcove) (a : Axis) :
    a.eval t ∈ Set.Icc (bottom a : ℝ) ((bottom a : ℝ) + 1) := by
  rcases a with ⟨i,h⟩|⟨⟨⟩⟩
  · obtain ⟨h₁,h₂⟩ := ht.1 i
    rw [Axis.eval_inl]
    fin_cases h <;> constructor <;> norm_num [bottom] <;> linarith
  · simp [Axis.eval_inr, bottom]

private theorem lows_lower {t : TorusAngles} (ht : t ∈ alcove) {i : Fin 3} (hi : i ∈ t.roots) :
    (lowerAxis t i).eval t = (bottom (lowerAxis t i) : ℝ) + 1 := by
  obtain ⟨h₁,h₂⟩ := ht.1 i
  have he := endpoint (k := 0) ⟨by push_cast; linarith, by push_cast; linarith⟩
    (TorusAngles.mem_roots.mp hi)
  push_cast at he
  unfold lowerAxis upper
  simp only [decide_eq_true_eq]
  split <;> rw [Axis.eval_inl]
  · change -2 * _ = ↑(-1 : ℤ) + (1 : ℝ)
    push_cast; linarith
  · rename_i h
    change 2 * _ = ↑(0 : ℤ) + (1 : ℝ)
    push_cast
    rcases he with e|e
    · exact (h (by linarith)).elim
    · linarith

private theorem lows_iff {t : TorusAngles} (ht : t ∈ alcove) (a : Axis) :
    a ∈ lows t ↔ a.eval t = (bottom a : ℝ) + 1 := by
  rw [mem_lows]
  constructor
  · rintro ⟨_,hi,rfl⟩
    exact lows_lower ht hi
  · rcases a with ⟨i,h⟩|⟨⟨⟩⟩
    · rw [Axis.eval_inl]
      intro he
      fin_cases h
      · norm_num [bottom] at he
      · change 2 * _ = ↑(0 : ℤ) + (1 : ℝ) at he
        push_cast at he
        refine ⟨i, TorusAngles.mem_roots.mpr ⟨1, by push_cast; linarith⟩, ?_⟩
        have h : t i.castSucc ≠ 0 := by linarith
        simp only [lowerAxis, upper, decide_eq_true_eq, ite_eq_right h]
        rfl
      · change -2 * _ = ↑(-1 : ℤ) + (1 : ℝ) at he
        push_cast at he
        refine ⟨i, TorusAngles.mem_roots.mpr ⟨0, by push_cast; linarith⟩, ?_⟩
        have h : t i.castSucc = 0 := by linarith
        simp only [lowerAxis, upper, decide_eq_true_eq, ite_eq_left h]
        rfl
    · simp [Axis.eval_inr, bottom]

public theorem lows_displacement {r t : TorusAngles} (hr : r ∈ alcove) (ht : t ∈ alcove)
    {a : Axis} (ha : a ∈ axes r) :
    a ∈ lows r ↔ a.eval (t-r) < 0 ∨ (a.eval (t-r) = 0 ∧ a ∈ lows t) := by
  rw [lows_iff hr, lows_iff ht, map_sub]
  exact displacement (axis_bounds hr a) (mem_axes_eval.mp ha) (axis_bounds ht a)

private theorem minus_iff {t : TorusAngles} {c : Chamber} (ht : t ∈ c.cell) (j : Weight) :
    j ∈ t.res \ c.plus t ↔ j.eval t = (c.floor j : ℝ) + 1 := by
  simp only [Finset.mem_sdiff, TorusAngles.mem_res, Chamber.plus, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · exact fun ⟨h,h'⟩ => (endpoint (ht.2 j) h).resolve_left h'
  · intro he
    exact ⟨⟨c.floor j + 1, by rw [he, Int.cast_add, Int.cast_one]⟩, by linarith⟩

public theorem minus_displacement {r t : TorusAngles} {c : Chamber} (hr : r ∈ c.cell)
    (ht : t ∈ c.cell)
    {j : Weight} (hj : j ∈ r.res) :
    j ∈ r.res \ c.plus r ↔
      j.eval (t-r) < 0 ∨ (j.eval (t-r) = 0 ∧ j ∈ t.res \ c.plus t) := by
  rw [minus_iff hr, minus_iff ht, map_sub]
  exact displacement (hr.2 j) (TorusAngles.mem_res.mp hj) (ht.2 j)

public theorem exists_strict {t : TorusAngles} {c : Chamber} (ht : t ∈ c.cell) :
    ∃ d : TorusAngles, (∀ a ∈ axes t, a ∉ lows t → 0 ≤ a.eval d) ∧
      (∀ j ∈ t.res, j ∉ t.res \ c.plus t → 0 < j.eval d) := by
  obtain ⟨s, hs⟩ := c.inhabited_cell
  have hs' : s ∈ alcove :=
    ⟨fun i => ⟨(hs.1.1 i).1.le, (hs.1.1 i).2.le⟩, hs.1.2.1.le, hs.1.2.2.le⟩
  refine ⟨s-t, ?_, ?_⟩
  · intro a ha h
    exact not_lt.mp (fun hneg => h ((lows_displacement ht.1 hs' ha).mpr (Or.inl hneg)))
  · intro j hj h
    have he : j ∈ c.plus t := by
      by_contra he'
      exact h (Finset.mem_sdiff.mpr ⟨hj,he'⟩)
    simp only [Chamber.plus, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [map_sub, he, sub_pos]
    exact (hs.2 j).1

end Yamabe.TorusCap.LowModes.Signs

end

end OAI
