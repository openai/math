module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.Separation
import OAI.NumberTheory.Langlands.Ratio
import OAI.Optimization.Langlands.Lex
import Mathlib.SetTheory.Cardinal.Order

/-!
# Lexicographic part of the ratios theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ratios

open Optimization.Langlands

open ArithmeticIntersections Arith Point Set
open scoped Ac

/-!
## Elementary ratio rules
-/

section Basic

variable {R : Arith} {l a : R.C → ℝ}

theorem ratio_iso (hl : IsTorsionSize l) (ha : a ∈ ratioSet l)
    {X Y : R.C} (e : IsoA X Y) : a X = a Y :=
  ratioSet_subset (isClosed_eq (_root_.continuous_apply X) (_root_.continuous_apply Y))
    (fun N _ h => (hl.ratio N h).read.iso e) ha

theorem ratio_bip (hl : IsTorsionSize l) (ha : a ∈ ratioSet l)
    (X Y : R.C) : a (bip X Y) = a X + a Y :=
  ratioSet_subset (isClosed_eq (_root_.continuous_apply _)
    ((_root_.continuous_apply X).add (_root_.continuous_apply Y)))
    (fun N _ h => (hl.ratio N h).read.bip X Y) ha

theorem ratio_zero (hl : IsTorsionSize l) (ha : a ∈ ratioSet l) : a 0 = 0 :=
  ratioSet_eq_coord ha _ _ fun N _ h => (hl.ratio N h).read.zero

theorem degree (R : Arith) : IsTorsionSize R.deg :=
  (IsBoundedSize.degree R).toIsTorsionSize

theorem deg_pos (N : R.C) [IsTorsion N] : 0 < R.deg N ↔ ¬ IsZeroA N := by
  rw [← R.deg_eq_zero, lt_iff_le_and_ne, ne_comm, and_iff_right (R.deg_nonneg _)]

theorem peak_maximal {I : Type*} {K : Set (I → ℝ)} {a : I → ℝ} (h : IsPeak K a) :
    Maximal (· ∈ K) a := by
  refine ⟨h.mem, ?_⟩
  intro b hb le i
  have e := (h.eq_of_avg hb hb (a := 1) zero_le_one (b := 0) le_rfl (fun j => by simpa using le j) i).1
  simpa using e.le

variable (s : Scene R)
include s

theorem Scene.not_generic {x : Point R} (h : x.coord ∈ Maxima R) : ¬ x.IsGeneric := by
  intro hx
  obtain ⟨y,hy⟩ := s.inhabited
  rw [isGeneric_iff] at hx hy
  subst x
  exact hy (le_antisymm (Point.le_iff.mpr (h.2 (s.mem y (by rwa [isGeneric_iff])) y.generic_le))
    y.generic_le)

theorem Scene.nonempty : (D R).Nonempty := by
  obtain ⟨x,hx⟩ := s.inhabited
  exact ⟨_, s.mem x hx⟩

theorem Scene.peak_to_point [HavePointCore] (h : IsPeak (D R) a) : Nongeneric a := by
  obtain ⟨x,rfl⟩ := HavePointCore.peak (degree R) h
  exact ⟨x, s.not_generic (peak_maximal h), rfl⟩

end Basic

/-!
## Priorities and lexicographic maxima

We can lex-max starting with any well-ordered list of objects, possibly partial
or redundant with respect to isomorphism classes, and obtain a peak and also
a winner with respect to a priority on isomorphism classes.

In particular, the maximum with respect to any priority exists and is a peak.
-/

section Lex

variable {R : Arith} {l a b : R.C → ℝ}

theorem Priority.ahead_antisymm (P : Priority R) (hl : IsTorsionSize l)
    (ha : a ∈ ratioSet l) (hb : b ∈ ratioSet l)
    (ab : Ahead P.obj a b) (ba : Ahead P.obj b a) : a = b := by
  have e (i : P.ι) : a (P.obj i) = b (P.obj i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact le_antisymm (ba i fun j hj => (ih j hj).symm) (ab i ih)
  funext X
  obtain ⟨i,⟨f⟩⟩ := P.covers X
  rw [ratio_iso hl ha f, ratio_iso hl hb f, e]

theorem Priority.eq (P : Priority R) (hl : IsTorsionSize l)
    (ha : P.Wins (ratioSet l) a) (hb : P.Wins (ratioSet l) b) : a = b :=
  P.ahead_antisymm hl ha.1 hb.1 (ha.2 b hb.1) (hb.2 a ha.1)

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι]

private theorem compress (obj : ι → R.C) (ho : Function.Surjective obj) :
    ∃ P : Priority R, ∀ {l a b : R.C → ℝ}, IsTorsionSize l →
      a ∈ ratioSet l → b ∈ ratioSet l → Ahead obj a b → Ahead P.obj a b := by
  let P : Priority R := {
    ι := {i : ι // ∀ j, IsoA (obj i) (obj j) → i ≤ j}
    obj i := obj i.val
    unique i j f := Subtype.ext (le_antisymm (i.property _ f) (j.property _ f.symm))
    covers X := by
      obtain ⟨i,⟨f⟩,h⟩ := wellFounded_lt.has_min {i | Nonempty (IsoA X (obj i))} (by
        obtain ⟨j,rfl⟩ := ho X
        exact ⟨j,⟨.refl _⟩⟩)
      exact ⟨⟨i, fun j g => not_lt.mp (h j ⟨f.trans g⟩)⟩, ⟨f⟩⟩
  }
  refine ⟨P, ?_⟩
  intro l a b hl ha hb h i hi
  apply h i.val
  intro j hj
  obtain ⟨k,⟨f⟩⟩ := P.covers (obj j)
  rw [ratio_iso hl ha f, ratio_iso hl hb f, hi k ((k.property j f.symm).trans_lt hj)]

theorem priority_nonempty (R : Arith) : Nonempty (Priority R) := by
  let : LinearOrder R.C := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT R.C := WellOrderingRel.isWellOrder.wf
  obtain ⟨P,_⟩ := compress (fun X : R.C => X) Function.surjective_id
  exact ⟨P⟩

variable [HavePointCore]

theorem lex_extend (hl : IsTorsionSize l) (hne : (ratioSet l).Nonempty) (obj : ι → R.C) :
    ∃ a, IsPeak (ratioSet l) a ∧ Wins (ratioSet l) a ∧
      ∀ b ∈ ratioSet l, Ahead obj a b := by
  let : LinearOrder R.C := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT R.C := WellOrderingRel.isWellOrder.wf
  let o : Lex (ι ⊕ R.C) → R.C := fun i => Sum.elim obj id (ofLex i)
  have sur : Function.Surjective o := fun X => ⟨toLex (.inr X), rfl⟩
  let : WellFoundedLT (Lex (ι ⊕ R.C)) := Sum.lex_wf wellFounded_lt wellFounded_lt
  obtain ⟨a,ha,h⟩ := exists_lex_max (HavePointCore.compact_ratioSet hl) hne (fun i a => a (o i))
    (fun i => (_root_.continuous_apply (o i)).continuousOn.upperSemicontinuousOn)
  obtain ⟨P,hP⟩ := compress o sur
  refine ⟨a, .of_lex o sur ha h, ⟨P, ha, fun b hb => hP hl ha hb (h b hb)⟩, ?_⟩
  intro b hb i hi
  apply h b hb (toLex (.inl i))
  intro j hj
  cases hj with
  | inl hji => exact hi _ hji

theorem winner (hl : IsTorsionSize l) (hne : (ratioSet l).Nonempty) (P : Priority R) :
    ∃! a, P.Wins (ratioSet l) a := by
  obtain ⟨a,ha,-,h⟩ := lex_extend hl hne P.obj
  exact ⟨a, ⟨ha.mem,h⟩, fun _ hb => P.eq hl hb ⟨ha.mem,h⟩⟩

theorem Wins.peak (h : Wins (ratioSet l) a) (hl : IsTorsionSize l) : IsPeak (ratioSet l) a := by
  obtain ⟨P,ha⟩ := h
  obtain ⟨b,hb,-,h⟩ := lex_extend hl ⟨_,ha.1⟩ P.obj
  rwa [P.eq hl ha ⟨hb.mem,h⟩]

/-- fc:orb:lex. See also `ratio_iso`, `degree` and `deg_pos`. -/
theorem lex_points (hl : IsTorsionSize l) (N : R.C) [IsTorsion N] (hp : 0 < l N)
    (P : Priority R) :
    (∃! a, P.Wins (ratioSet l) a) ∧
      ∀ a, P.Wins (ratioSet l) a → ∃ x : Point R, x.coord = a :=
  ⟨winner hl ⟨_,ratio_mem l N hp⟩ P,
    fun _ ha => HavePointCore.peak hl (Wins.peak ⟨P,ha⟩ hl)⟩

end Lex

/-!
## Every nongeneric is a lexicographic winner

We can force winners into any given open orbit, by putting an appropriate
test first. To hit the desired point, translate back. Only need translation
of points, not of general ratios.
-/

section Win

namespace Scene

variable [HavePointCore] {R : Arith} (s : Scene R)
include s

theorem test {K U : Set (Point R)} (hK : IsCompact K) (hn : generic R ∉ K)
    (ho : IsOpen U) (hs : K ⊆ U) (ε : ℝ) (he : 0 < ε) :
    ∃ (X : R.C) (r : ℝ), 0 < r ∧ (∀ x : Point R, x X / r ≤ 1) ∧
      (∀ x ∈ K, 1 - ε ≤ x X / r) ∧ (∀ x ∉ U, x X / r ≤ ε) := by
  obtain ⟨t,l,h⟩ := PointTest.exists_resp ho.isClosed_compl.isCompact hK (by
    intro x hx y hy le
    have ng : ¬ x.IsGeneric := by
      rw [isGeneric_iff]
      rintro rfl
      exact hn hx
    cases s.maximal x y ng le
    exact hy (hs hx)) ε he
  refine ⟨t.f.range.quot, _, t.pos, ?_, ?_, ?_⟩
  all_goals
    intro x
    rw [t.quot, mul_div_cancel_right₀ _ t.pos.ne']
  · linarith only [t.nonneg x]
  · intro hx; linarith only [h x hx]
  · intro hx; linarith only [l x hx]

private theorem close {U : Set (Point R)} (ho : IsOpen U) {x : Point R}
    (hx : ¬ x.IsGeneric) (hu : x ∈ U) : ∃ y ∈ U, Wins (D R) y.coord := by
  obtain ⟨X,r,hr,-,hi,lo⟩ := s.test isCompact_singleton
    (Ne.symm (isGeneric_iff.not.mp hx)) ho
    (singleton_subset_iff.mpr hu) (1/4) (by norm_num)
  obtain ⟨a,ha,hw,h⟩ := lex_extend (degree R) s.nonempty (fun _ : ℕ => X)
  obtain ⟨y,-,rfl⟩ := s.peak_to_point ha
  refine ⟨y, ?_, hw⟩
  have le : x X / r ≤ y X / r := div_le_div_of_nonneg_right
    (h _ (s.mem x hx) 0 (by simp)) hr.le
  by_contra hy
  linarith only [le, hi x rfl, lo y hy]

theorem wins (x : Point R) (hx : ¬ x.IsGeneric) : Wins (D R) x.coord := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (s.mobile x hx)
  obtain ⟨y,hy,P,hP⟩ := s.close ho hx hu
  obtain ⟨F,t,hf,rfl,ng,e⟩ := hU hy
  obtain ⟨a,ha,hw,h⟩ := lex_extend (degree R) s.nonempty (t ∘ P.obj)
  obtain ⟨z,hz,rfl⟩ := s.peak_to_point ha
  suffices x = z by rwa [this]
  apply hf
  apply Point.coord_injective
  have m := s.mem _ (ng z hz)
  apply P.ahead_antisymm (degree R) hP.1 m (hP.2 _ m)
  unfold Ahead
  simp only [e]
  exact h _ (s.mem x hx)

theorem wins_iff (a : R.C → ℝ) : Wins (D R) a ↔ Nongeneric a := by
  refine ⟨fun h => s.peak_to_point (h.peak (degree R)), ?_⟩
  rintro ⟨x,hx,rfl⟩
  exact s.wins x hx

theorem peak_iff (a : R.C → ℝ) : IsPeak (D R) a ↔ Nongeneric a :=
  ⟨s.peak_to_point, fun h => ((s.wins_iff a).mpr h).peak (degree R)⟩

end Scene

end Win

end OAI.NumberTheory.Langlands.FundamentalCurve.Ratios
