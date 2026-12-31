module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View.Good
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Scene.Basic

/-!
# Normalizing the units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

variable {C : Base}

/-- Exchange of units bringing a physical view to multiplier one
at unit amplitude. -/
structure Warp (v : View C) where
  s : Spindle C.R
  dry (w) : v.Cut w → (s.X w).Cut
  wet (w p a b) : v.Win w p a b → Win (s.X w) p a b
  map (w u) : Mor (v.T w).obj (v.T u).obj → Mor (s.X w).obj (s.X u).obj
  dry_mono w : Monotone (dry w)
  dry_bot w : dry w ⊥ = ⊥
  dry_top w : dry w ⊤ = ⊤
  map_id w : map w w (aid _) = aid _
  map_seq w u t f g : map w t (f ≫ₐ g) = map w u f ≫ₐ map u t g
  push_dry w u f x :
    ((s.X w).map (s.X u) (map w u f)).push (dry w x) =
      dry u (((v.T w).map (v.T u) f).push x)
  push_wet w u f p a b x :
    (((C.prime p).reduce a b).map (map w u f)).push (wet w p a b x) =
      wet u p a b ((((C.prime p).reduce a b).map f).push x)
  slide w p {a b c d} : a ≤ c → b ≤ d → ∀ x,
    ((C.prime p).slide a b c d _).push (wet w p a b x) =
      wet w p c d (((C.prime p).slide a b c d _).push x)
  translate w p {a b c d} (h : width a b = width c d) x :
    (C.prime p).translate h _ (wet w p a b x) =
      wet w p c d ((C.prime p).translate h _ x)

  sp_dry w x p a b :
    sp _ p a b (dry w x) = wet w p a b (v.sp w p a b x)
  rad (p) {u w} : 0 ≤ u → u ≤ w →
    map w u (v.rad p u w) = s.rad w u (Finsupp.single p (w-u))

variable [C.R.Coherent] [C.R.Complete] in
/-- Conditions for grading a good view. -/
structure Warp.Good {v : View C} (e : Warp v) : Prop where
  good : v.Good
  valid : e.s.Valid C.pal {⊥} 1
  dry w : Fit v.c (e.dry w)
  wet w p a b : Fit v.c (e.wet w p a b)
  fee w x : -(v.cost w x) ≤ (e.s.X w).d (e.dry w x)
  box {w} : 0 ≤ w → ∀ D, e.dry w (v.box w D) = e.s.box w D

variable {V : ∀ i, View (A i)}

/-- Packaging the physical input and its normalization. -/
structure Reel (r : Base.Relay U A B) (S : Source V) where
  e (i : I) : Warp (V i)

namespace Reel

variable {S : Source V} (R : Reel r S)

def lift {w u} (f : Arrows V w u) := fun i => (R.e i).map w u (f i)
def dry (w) (x : ∀ i, (V i).Cut w) := fun i => (R.e i).dry w (x i)
def wet (w p a b) (x : ∀ i, (V i).Win w p a b) := fun i => (R.e i).wet w p a b (x i)

@[instance_reducible]
def scene : Scene r S.n where
  s i := (R.e i).s
  k := S.k
  c w i := {
    toFun j := (R.e i).dry w (S.stair w i j)
    monotone := ((R.e i).dry_mono w).comp (S.stair w i).monotone
    first := by rw [RankStair.first, Warp.dry_bot]
    last := by rw [RankStair.last, Warp.dry_top]
  }

private theorem coe_sum {J : Type} (s : Finset J) (f : J → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private theorem real_budget {J : Type} [Fintype J] (f : J → EReal) (t : ℝ)
    (h : ∑ j, f j ≤ ↑t) (hp : ∀ j, 0 ≤ f j) :
    ∃ z : J → ℝ, (∑ j, z j) ≤ t ∧ (∀ j, 0 ≤ z j) ∧ ∀ j, f j = ↑(z j) := by
  have e (j) : ((f j).toReal : EReal) = f j := by
    have hj := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ j)).trans h
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hj)
      (ne_bot_of_le_ne_bot (by simp) (hp j))
  refine ⟨_, ?_, ?_, fun j => (e j).symm⟩
  · simpa only [← EReal.coe_le_coe_iff, coe_sum, e]
  · exact fun j => EReal.coe_nonneg.mp (by rw [e]; exact hp j)

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]

structure Good : Prop where
  balanced : S.Balanced U
  warp : ∀ᶠ i in U.f, (R.e i).Good

namespace Good

variable {R} (h : R.Good) {w u : ℝ}

include h

theorem ready (hw : 0 ≤ w) : (R.scene.rail w).Ready U w where
  neutral := h.warp.mono fun _ hi => (hi.valid.shaft.node hw).neutral
  width := h.warp.mono fun _ hi => (hi.valid.shaft.node hw).rank.trans (one_mul _)
  cost ε hε := by
    filter_upwards [h.warp, h.balanced.clear hw ε hε] with i hi hc
    obtain ⟨z, hz, hp, e⟩ := real_budget _ _ hc (fun _ => hi.good.regular.cost_nonneg hw _)
    refine ⟨z, hz, hp, fun j => ?_⟩
    rw [EReal.coe_neg, ← e j]
    exact hi.fee w (S.stair w i j)

theorem level (hw : 0 ≤ w) : R.scene.Level w (fun _ => ⊤) := by
  apply (h.balanced.hist hw).congr'
  filter_upwards [h.warp] with i hi
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [top_inf_eq, Sb.rk_top]
  have e := (hi.valid.shaft.node hw).rank.trans (one_mul _)
  exact congrArg₂ (· - ·) ((hi.dry w).rank _).symm (congrArg (_ * ·) e.symm)

theorem admits {f : Arrows V w u} (hf : S.Admits U w u f) :
    (R.scene.rail w).Admits U (R.scene.rail u) (R.lift f) := by
  have hw := h.ready hf.src
  have hu := h.ready hf.dst
  refine ⟨hw.active, hu.active, ?_⟩
  filter_upwards [hw.stack, hu.stack, hf.le] with i hi hj he
  exact ⟨hi, hj, fun j =>
    le_of_eq_of_le ((R.e i).push_dry w u (f i) _) ((R.e i).dry_mono u (he j))⟩

private theorem letter (hu : 0 ≤ u) (hle : u ≤ w) (p : Nat.Primes) :
    (R.scene.rail w).Admits U (R.scene.rail u) (R.scene.rad w u (Finsupp.single p (w-u))) := by
  have e : R.lift (fun i => (V i).rad p u w) =
      R.scene.rad w u (Finsupp.single p (w-u)) :=
    funext fun i => (R.e i).rad p hu hle
  rw [← e]
  exact h.admits (h.balanced.hop p hu hle)

set_option backward.isDefEq.respectTransparency.types false in
private theorem letters {a : Ix} (g : Hop w u a) :
    (R.scene.rail w).Admits U (R.scene.rail u) (R.scene.rad w u a) := by
  induction a using Finsupp.induction generalizing w with
  | zero =>
    have e := g.sub_degree
    rw [map_zero, sub_zero] at e
    subst w
    simpa only [sub_self, Finsupp.single_zero] using h.letter g.tgt le_rfl ⟨2, Nat.prime_two⟩
  | single_add p t a hp _ ih =>
    rw [Finsupp.notMem_support_iff] at hp
    have ht : 0 ≤ t := by
      simpa [hp] using g.nn p
    have ha : 0 ≤ a := by
      intro q
      rcases eq_or_ne q p with rfl|hne
      · rw [hp, Finsupp.zero_apply]
      · simpa [Finsupp.single_eq_of_ne hne] using g.nn q
    have g2 : Hop (w-t) u a := by
      refine ⟨ha, g.tgt, ?_⟩
      simpa only [map_add, Finsupp.degree_single, ← sub_sub] using g.sub_degree
    have g1 : Hop w (w-t) (Finsupp.single p t) :=
      ⟨Finsupp.single_nonneg.mpr ht, g2.src, by rw [Finsupp.degree_single]⟩

    have one := h.letter g2.src (sub_le_self w ht) p
    rw [sub_sub_cancel] at one
    have both := one.seq (ih g2)
    refine ⟨both.left, both.right, ?_⟩
    filter_upwards [h.warp, both.often] with i hi he
    exact (congrArg
      ((R.scene.rail w).s i |>.Filtered ((R.scene.rail u).s i))
      (hi.valid.shaft.comp g1 g2)).mp he

theorem path : R.scene.Path where
  valid := h.warp.mono fun _ hi => hi.valid.shaft
  ready := h.ready
  level := h.level
  admits := h.letters

end Good

end Reel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
