module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Plateau
import Mathlib.Tactic.FinCases

/-!
# The plane

Rectangles and geometry at a positive price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
abbrev Two := Fin 2

variable {i j : Two} {w z : Vec Two}

theorem two (h : i ≠ j) (k) : k = i ∨ k = j := by
  unfold Two at *
  omega

def emb {I} (i j : I) (h : i ≠ j) : Two ↪ I where
  toFun k := if k = 0 then i else j
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,Ne.symm h]

@[simp] theorem emb_zero {I} (i j : I) (h : i ≠ j) : emb i j h 0 = i := rfl
@[simp] theorem emb_one {I} (i j : I) (h : i ≠ j) : emb i j h 1 = j := rfl

theorem univ_two (h : i ≠ j) : Finset.univ = ({i,j} : Finset Two) := by
  ext k; simpa using two h k

theorem linear_two (h : i ≠ j) (z : Vec Two) (x) :
    z.linear x = z i * x i + z j * x j := by
  simp [Vec.linear,univ_two h,h]

theorem rest_two (h : i ≠ j) (w z : Vec Two) : w.rest z i = z j * w j := by
  simp [Vec.rest,linear_two h,Vec.span]

namespace Family

variable (F : Family D)

theorem area (w : Vec Two) (h : i ≠ j) : (F.field w).vol = w i * w j := by
  simp [F.vol_eq,univ_two h,h]


theorem token_two (w z : Vec Two) (h : i ≠ j) :
    F.token w z i = w j / z i := by
  rw [token_eq,F.area w h,Vec.span,mul_comm (z i),mul_div_mul_left _ _ (w.pos i).ne']

theorem axis_rank_two (w : Vec Two) (h : i ≠ j) {a} (ha : a ∈ Icc 0 (w i)) :
    rk ((F.box w).axis i a) = w j * a := by
  rw [F.axis_rank _ _ ha.1 ha.2, F.area w h, mul_div_cancel_left₀ _ (w.pos i).ne']

theorem rectangle_level (h : i ≠ j) (w : Vec Two) {a b t}
    (ht : z i * a + z j * b ≤ t) :
    (F.box w).axis i a ⊓ (F.box w).axis j b ≤ (F.cost w z).cut t := by
  rw [Box.axis,Box.axis,F.cut,← Grid.cut_inter _ (Box.upper_axis ..) (Box.upper_axis ..)]
  apply Grid.cut_mono _ ((Box.upper_axis ..).inter (Box.upper_axis ..)) (z.upper _)
  rintro x ⟨hx,hy⟩
  change -a ≤ x i at hx
  change -b ≤ x j at hy
  change -t ≤ z.linear x
  rw [linear_two h]
  linarith only [ht,mul_le_mul_of_nonneg_left hx (z.pos i).le,
    mul_le_mul_of_nonneg_left hy (z.pos j).le]

theorem level_axis (h : i ≠ j) (w : Vec Two) {a t} (ht : t ≤ z i * a) :
    (F.cost w z).cut t ≤ (F.box w).axis i a := by
  apply cut_le _ (z.upper _) (Box.upper_axis ..)

  filter_upwards [(F.box w).ae_mem] with x hx
  intro g
  change -t ≤ z.linear x at g
  rw [linear_two h] at g
  apply le_of_mul_le_mul_left _ (z.pos i)
  linarith only [ht,g,mul_nonpos_of_nonneg_of_nonpos (z.pos j).le (show x j ≤ 0 from hx.2 j)]

theorem slab (h : i ≠ j) (w : Vec Two) {a b t} (d)
    (ht : t ≤ z i * a + z j * b) :
    (F.cost w z).cut t ⊓ (F.box w).axis j d ≤
      ((F.cost w z).cut t ⊓ (F.box w).axis j b) ⊔
      ((F.box w).axis i a ⊓ (F.box w).axis j d) := by
  simp only [F.cut, Box.axis]
  have l := (z.upper t).inter (Box.upper_axis j b)
  have r := (Box.upper_axis i a).inter (Box.upper_axis j d)
  rw [← Grid.cut_inter _ (z.upper _) (Box.upper_axis ..),
    ← Grid.cut_inter _ (z.upper _) (Box.upper_axis ..),
    ← Grid.cut_inter _ (Box.upper_axis ..) (Box.upper_axis ..),
    ← Grid.cut_union _ l r]
  apply Grid.cut_mono _ ((z.upper _).inter (Box.upper_axis ..)) (l.union r)
  rintro x ⟨g,k⟩
  rcases le_total (-b) (x j) with hb|hb
  · exact Or.inl ⟨g,hb⟩
  refine Or.inr ⟨?_,k⟩
  change -t ≤ z.linear x at g
  rw [linear_two h] at g
  change -a ≤ x i
  apply le_of_mul_le_mul_left _ (z.pos i)
  linarith only [g,ht,mul_le_mul_of_nonneg_left hb (z.pos j).le]


theorem level_le (h : i ≠ j) {t s} (hs : t < s) {r : (F.box w).L}
    (k : ∀ a b, 0 ≤ a → 0 < b → b ≤ w j → z i * a + z j * b ≤ s →
      (F.box w).axis i a ⊓ (F.box w).axis j b ≤ r) :
    (F.cost w z).cut t ≤ r := by
  let δ := (s-t)/z j
  have p : 0 < δ := div_pos (sub_pos.mpr hs) (z.pos _)
  have aux (n : ℕ) (d : ℝ) (hd : d ≤ n*δ) (hw : d ≤ w j) :
      (F.cost w z).cut t ⊓ (F.box w).axis j d ≤ r := by
    induction n generalizing d with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hd
      rw [Box.axis_bot _ _ hd]
      exact inf_le_right.trans bot_le
    | succ n ih =>
      rcases le_or_gt d 0 with dn|dp
      · rw [Box.axis_bot _ _ dn]
        exact inf_le_right.trans bot_le
      let a := (s-z j*d)/z i
      have e : z i*a = s-z j*d := mul_div_cancel₀ _ (z.pos _).ne'
      have g : z j*δ = s-t := mul_div_cancel₀ _ (z.pos _).ne'
      push_cast at hd
      refine (F.slab h w (a := a) (b := d-δ) d (by linarith only [e,g])).trans
        (sup_le (ih _ (by linarith) (by linarith)) ?_)
      rcases le_total 0 a with ha|ha
      · exact k a d ha dp hw (by linarith only [e])
      · rw [Box.axis_bot _ _ ha]
        exact inf_le_left.trans bot_le

  obtain ⟨n,hn⟩ := exists_nat_gt (w j / δ)
  simpa using aux n _ ((div_lt_iff₀ p).mp hn).le le_rfl

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
