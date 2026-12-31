module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Shade calculus on cuts

Two levels of matching cuts: reduction-compatible (`Reduces`), and
pullback (`Matches`). Reduction is stable under push and join;
pullback under pull, join, meet. With these levels, payments by error
estimates (costs of defects) can be compared without assuming additive
costs at the wide lamp.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

open scoped Ac

variable {B : Bench} {p q : Lamp B} {S : Shade p q}
variable (H : S.Sound)
include H

lemma Sound.faithful : S.incl.Faithful := by
  rw [H.exact.faithful_iff]
  intro X hX
  rw [← (len_faithful _).eq_zero] at hX ⊢
  have h := H.length X
  rw [hX, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left q.pos.ne'

lemma Sound.ν_incl (X : q.C) : p.ν (S.incl X) = q.ν X := by
  have h (r : Lamp B) (Y : r.C) (hY : r.τ.app Y = 0) :
      r.ν Y = r.factor * len _ Y := by
    have := (len r.C).sb_add_quot (r.deep Y)
    simp only [ν, deep, hY, Mor.range_zero, Length.sb_bot, zero_add] at *
    rw [this]
  rw [h p _ (H.kills X), h q _ (H.zero X), H.length]

variable {X Y : B.N} {U V : p.Cut X} {u v : q.Cut X}

lemma Reduces.unique (a : S.Reduces U u) (b : S.Reduces U v) : u = v :=
  H.faithful.sub_injective (Eq.trans a.symm b)

lemma Matches.reduces (a : S.Matches U u) : S.Reduces U u := by
  subst_vars
  exact (H.epic X).push_pull _

lemma Matches.deep_le (a : S.Matches U u) : p.deep _ ≤ U := by
  cases a
  rw [← H.ker]
  exact Mor.ker_le_pull ..

lemma Reduces.matches_of_deep_le (a : S.Reduces U u) (b : p.deep _ ≤ U) :
    S.Matches U u := by
  unfold Reduces at a
  rw [Matches, lift, ← a, Mor.pull_push, H.ker, sup_eq_left.mpr b]

lemma Sound.matches_top (X : B.N) : S.Matches (⊤ : p.Cut X) ⊤ := by
  have a : S.Reduces (⊤ : p.Cut X) ⊤ := by
    rw [Reduces, Mor.push_top, (H.epic X).range, AF.sub_top]
  exact a.matches_of_deep_le H le_top

lemma Sound.matches_deep (X : B.N) : S.Matches (p.deep (p.eval X)) ⊥ := by
  rw [Matches, lift, AF.sub_bot, Mor.pull_bot, H.ker]

lemma Reduces.sup (a : S.Reduces U u) (b : S.Reduces V v) :
    S.Reduces (U ⊔ V) (u ⊔ v) := by
  unfold Reduces at *
  rw [Mor.push_sup, H.exact.sub_sup, a, b]

lemma Matches.inf (a : S.Matches U u) (b : S.Matches V v) :
    S.Matches (U ⊓ V) (u ⊓ v) := by
  unfold Matches lift at *
  rw [a, b, H.exact.sub_inf, Mor.pull_inf]

lemma Matches.sup (a : S.Matches U u) (b : S.Matches V v) :
    S.Matches (U ⊔ V) (u ⊔ v) := by
  unfold Matches lift at *
  rw [a, b, H.exact.sub_sup, (H.epic X).pull_sup]

lemma Sound.reduces_sup {J : Type} (U : J → p.Cut X) (u : J → q.Cut X)
    (a : ∀ j, S.Reduces (U j) (u j)) (s : Finset J) :
    S.Reduces (s.sup U) (s.sup u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Reduces, AF.sub_bot]
  | @insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (a j).sup H ih

lemma Sound.matches_inf {J : Type} (U : J → p.Cut X) (u : J → q.Cut X)
    (a : ∀ j, S.Matches (U j) (u j)) (s : Finset J) :
    S.Matches (s.inf U) (s.inf u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty]
    exact H.matches_top _
  | @insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (a j).inf H ih

lemma Reduces.push (a : S.Reduces U u) (f : B.Arr X Y) :
    S.Reduces ((p.eye.map f).push U) ((q.eye.map f).push u) := by
  unfold Reduces at *
  rw [← Mor.seq_push, H.natural, Mor.seq_push, a, H.exact.sub_push]

lemma Matches.pull (a : S.Matches U u) (f : B.Arr Y X) :
    S.Matches ((p.eye.map f).pull U) ((q.eye.map f).pull u) := by
  unfold Matches lift at *
  rw [a, ← Mor.seq_pull, H.natural, Mor.seq_pull, H.exact.sub_pull]

lemma Sound.reduces_range (f : B.Arr X Y) :
    S.Reduces (p.eye.map f).range (q.eye.map f).range := by
  simpa using ((H.matches_top X).reduces H).push H f

lemma Reduces.push_p (a : S.Reduces U u) (f : Mor X Y) :
    S.Reduces ((p.eval.map f).push U) ((q.eval.map f).push u) :=
  a.push H (B.F.map f)

lemma Matches.pull_p (a : S.Matches U u) (f : Mor Y X) :
    S.Matches ((p.eval.map f).pull U) ((q.eval.map f).pull u) :=
  a.pull H (B.F.map f)

lemma Reduces.cover (a : S.Reduces U u) (f : B.Arr Y X) (h : (p.eye.map f).range = U) :
    (q.eye.map f).range = u := by
  subst U
  exact (H.reduces_range f).unique H a

lemma Sound.reduces_τ (U : p.Cut X) (u : q.Cut X) :
    S.Reduces ((p.τ.app _).push U) ((q.τ.app _).push u) := by
  rw [Reduces, H.zero, Mor.zero_push, AF.sub_bot]
  rw [← Mor.seq_push]
  have h : p.τ.app _ ≫ₐ S.reduce X = 0 := by
    rw [← Mor.range_le_ker_iff, H.ker]
    exact le_rfl
  rw [h, Mor.zero_push]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade
