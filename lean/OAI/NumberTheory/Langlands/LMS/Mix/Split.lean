module

public import OAI.NumberTheory.Langlands.LMS.Mix.HullBuild

/-!
# Split iff split grade by grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

section

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

namespace Space

def Fragmented (x : Space S X) : Prop :=
  ∀ g A (p : Part g X A), S.Split (Fiber.read S p (x g))

namespace Fragmented

variable {x : Space S X}

theorem single (p : Part g X A) (q : Part g X B)
    (h : S.Split (Fiber.read S p (x g))) :
    S.Split (Fiber.read S q (x g)) := by
  rw [← Fiber.read_change p q]
  exact h.act _

theorem tr (h : x.Fragmented) (e : IsoA X Y) : (tr e x).Fragmented := by
  intro g B q
  let p := q.tr e.symm
  change S.Split (Fiber.read S q (Fiber.tr e (x g)))
  rw [Fiber.read_tr p]
  exact (h _ _ p).act _

theorem zero : Fragmented (0 : Space S X) := by
  intro g A p
  rw [zero_apply, Fiber.read_zero]
  exact .zero _

theorem shift (h : x.Fragmented) (t : ℝ) : (shift x t).Fragmented := by
  intro g A p
  rw [shift_apply, Fiber.read_offset]
  exact (h _ _ p).shift _

theorem pair {y : Space S Y} (h : x.Fragmented) (k : y.Fragmented) :
    (pair x y).Fragmented := by
  intro g _ r
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx <;>
    rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · apply single (p.sum q)
    rw [Space.pair, Fiber.read_pair]
    exact (h _ _ p).sum (k _ _ q) _
  · apply single (p.left hy)
    rw [Space.pair, Fiber.read_pair_left]
    exact h _ _ p
  · apply single (q.right hx)
    rw [Space.pair, Fiber.read_pair_right]
    exact k _ _ q
  · have := r.mem
    simp [mem_supp_bip, hx, hy] at this

theorem of_pair {y : Space S Y} (h : Sep X Y) (k : (Space.pair x y).Fragmented) :
    x.Fragmented ∧ y.Fragmented := by
  constructor
  · intro g A p
    have l := k _ _ (p.left (sep_iff.mp h g p.mem))
    rwa [Space.pair, Fiber.read_pair_left] at l
  · intro g A q
    have l := k _ _ (q.right (fun hx => sep_iff.mp h g hx q.mem))
    rwa [Space.pair, Fiber.read_pair_right] at l

theorem of_put {a : S A} (h : (put S A a).Fragmented) : S.Split a := by
  have k := h _ _ (Part.self A)
  rwa [read_put] at k

end Fragmented
end Space
end

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
  {A : Row C} {X Y : Row (Mixed C)} {S : LMS C}

theorem fragmented {x : system S X} (h : (system S).Split x) : x.val.Fragmented := by
  induction h with
  | zero => exact Space.Fragmented.zero
  | shift _ t ih => exact ih.shift t
  | act _ e ih => exact ih.tr (iso e)
  | sum _ _ _ ih ik => exact ih.pair ik

theorem split_emb (x : S A) :
    (system S).Split (emb S x) ↔ S.Split x := by
  constructor
  · exact fun h => Space.Fragmented.of_put (fragmented h)
  · intro h
    induction h with
    | zero =>
      rw [Embedding.map_zero]
      exact .zero _
    | shift _ t ih =>
      rw [Embedding.map_shift]
      exact ih.shift _
    | act _ e ih =>
      rw [Embedding.map_act]
      exact ih.act e.mix
    | sum _ _ _ ih ik =>
      rw [Embedding.map_sum]
      exact ih.sum ik (Row.same ..)

theorem split_frag (x : system S X) (h : x.val.Fragmented) :
    (system S).Split x := by
  refine induction (fun Y => ∀ y : system S Y, y.val.Fragmented → (system S).Split y)
    ?_ ?_ ?_ X x h
  · intro B y k
    obtain ⟨_, rfl⟩ := emb_surj S B y
    exact (split_emb _).mpr (Space.Fragmented.of_put k)
  · intro _ _ ih ik hz z k
    obtain ⟨a, b, rfl⟩ := sum_surj S (Row.same ..) hz z
    have l := Space.Fragmented.of_pair (x := a.val) (y := b.val) (row_sep.mp hz) k
    exact (ih _ l.1).sum (ik _ l.2) _
  · intro _ _ ih e z k
    rw [← (system S).act_act_symm e z]
    exact (ih _ (k.tr (iso e.symm))).act _

theorem split_sum {h : X.Same Y} (k : X.Sep Y) {x y}
    (l : (system S).Split ((system S).sum h x y)) :
    (system S).Split x ∧ (system S).Split y :=
  have m := Space.Fragmented.of_pair (x := x.val) (y := y.val) (row_sep.mp k) (fragmented l)
  ⟨split_frag _ m.1, split_frag _ m.2⟩

end OAI.NumberTheory.Langlands.LMS.Mix
