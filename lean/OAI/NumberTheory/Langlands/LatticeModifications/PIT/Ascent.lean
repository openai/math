module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Rates
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Inner cuts under shade

The narrow cut sits at the inner edge of the wide lamp: its usual lift,
pushed by the inner scalar. Thus also functorial for images. Costs agree
for pairs of inner cuts, and to test pulling back several inner cuts and
intersecting we also give a cost estimate. The latter is for joint
injectivity; it suffices to test at the narrow lamp with an additional
test there on the joint kernel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

open scoped Ac

variable {B : Bench} {p q : Lamp B}

lemma range_inner {a : Scalar p.C} (ha : p.Inner a) (X : B.N) :
    (a.app (p.eval X)).range = (p.τ.app (p.eval X)).ker := by
  apply (len_faithful _).sb_eq
  · erw [Mor.range_le_ker_iff, nat p.τ (a.app (p.eval X)), ← Mor.range_le_ker_iff, ha.2]
    exact le_rfl
  · have h := (len p.C).ker_add_rk (a.app (p.eval X))
    rw [ha.2, deep, add_comm] at h
    exact add_right_cancel (h.trans ((len p.C).ker_add_rk _).symm)

/-- Narrow cut on the inside of the wide window. -/
def inside (S : Shade p q) (a : Scalar p.C) {X} (u : q.Cut X) : p.Cut X :=
  (a.app (p.eval X)).push (S.lift u)

variable {S : Shade p q} {X Y : B.N} {a : Scalar p.C}

lemma inside_le (ha : p.Inner a) (u : q.Cut X) :
    S.inside a u ≤ (p.τ.app (p.eval X)).ker := by
  rw [← range_inner ha X]
  exact Mor.push_le_range ..

variable (H : S.Sound) (ha : p.Inner a)
include H ha

lemma Reduces.inside {U : p.Cut X} {u : q.Cut X} (h : S.Reduces U u) :
    (a.app (p.eval X)).push U = S.inside a u := by
  unfold Reduces at h
  rw [Shade.inside, lift, ← h, Mor.pull_push, H.ker X, ← ha.2 X, Mor.push_sup,
    Mor.push_ker, sup_bot_eq]

lemma Sound.inside_bot (X) : S.inside a (⊥ : q.Cut X) = ⊥ := by
  rw [inside, ← show _ = S.lift _ from H.matches_deep X, ← ha.2 X, Mor.push_ker]

lemma Sound.pull_inside (u : q.Cut X) :
    (a.app (p.eval X)).pull (S.inside a u) = S.lift u := by
  rw [inside, Mor.pull_push, ha.2 X]
  exact sup_eq_left.mpr (Matches.deep_le H rfl)

lemma Sound.push_inside (u : q.Cut X) (f : Mor X Y) :
    (p.eval.map f).push (S.inside a u) = S.inside a ((q.eval.map f).push u) := by
  rw [inside, ← Mor.seq_push, ← nat a (p.eval.map f), Mor.seq_push]
  exact ((Matches.reduces H rfl).push_p H f).inside H ha

lemma Sound.wr_inside [ShadeTools] (u : q.Cut X) (Y : B.N) :
    p.wr (S.inside a u) Y = S.inside a (q.wr u Y) := by
  refine (ShadeTools.wr_scalar H.wide ha.1 (S.lift u) Y).trans ?_
  exact ((Matches.reduces H rfl).wr H Y).inside H ha

lemma Sound.sup_inside {J : Type} (w : J → q.Cut X) (s : Finset J) :
    s.sup (fun j => S.inside a (w j)) = S.inside a (s.sup w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.inside_bot ha]
  | @insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih, inside, inside, ← Mor.push_sup]
    exact ((Matches.sup H rfl rfl).reduces H).inside H ha

lemma Sound.cost_inside (u v : q.Cut X) :
    p.ν ((S.inside a u).defect (S.inside a v)) = q.ν (u.defect v) := by
  have h : (a.app (p.eval X)).ker ≤ S.lift v := by
    rw [ha.2]
    exact Matches.deep_le H rfl
  rw [inside, inside, cost_push _ _ h]
  exact (Matches.reduces H rfl).ν_defect H rfl

section
variable {J : Type} [Fintype J] {Z : J → B.N} (f : ∀ j, Mor X (Z j))

def joint (l : Lamp B) (f : ∀ j, Mor X (Z j)) (U : ∀ j, l.Cut (Z j)) : l.Cut X :=
  Finset.univ.inf fun j => (l.eval.map (f j)).pull (U j)

lemma Sound.inside_joint (u : ∀ j, q.Cut (Z j)) :
    S.inside a (joint q f u) =
      joint p f (fun j => S.inside a (u j)) ⊓ (p.τ.app (p.eval X)).ker := by
  rw [← range_inner ha, ← Mor.push_pull, inside]
  congr 1
  have step (v : J → p.Cut X) : (a.app (p.eval X)).pull (Finset.univ.inf v) =
      Finset.univ.inf (fun j => (a.app (p.eval X)).pull (v j)) := by
    apply eq_of_forall_le_iff
    intro z
    simp only [← Mor.push_le_iff, Finset.le_inf_iff]
  symm
  rw [joint, step]
  exact H.matches_inf _ _ (by
    intro j
    rw [← Mor.seq_pull, ← nat a (p.eval.map _), Mor.seq_pull, H.pull_inside ha]
    exact Matches.pull_p H rfl (f j)) _

lemma Sound.cost_joint (u : ∀ j, q.Cut (Z j)) (v : q.Cut X) :
    p.ν ((joint p f (fun j => S.inside a (u j))).defect (S.inside a v)) ≤
      q.ν ((joint q f u).defect v) + q.ν ((joint q f (fun _ => ⊥)).defect ⊥) := by
  rw [cost_of_inside _ (inside_le ha v), ← H.inside_joint ha, H.cost_inside ha]
  gcongr
  rw [← H.cost_inside ha, H.inside_bot ha,
    cost_inside_bot _ (inside_le ha _), H.inside_joint ha]
  apply mul_le_mul_of_nonneg_left ((len _).sb_mono ?_) p.pos.le
  refine le_inf (le_trans inf_le_left ?_) (inf_le_right.trans (inside_le ha v))
  apply Finset.le_inf
  intro j hj
  dsimp only
  rw [H.inside_bot ha, ← Mor.push_le_iff, ← Mor.seq_push,
    ← nat p.τ (p.eval.map (f j)), Mor.seq_push, Mor.push_le_iff, Mor.pull_bot]
  refine le_trans ?_ (inside_le (S := S) ha (u j))
  exact Mor.push_le_iff.mpr (Finset.inf_le hj)

end
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade

/-!
# Squeeze ascent under shade

A stage certificate at a narrow lamp gives a squeeze certificate
at a wide lamp on matching plates. We assume the wide lamp comes
with an inner scalar.

First transport the certificate to the *inner* plates: generation
is then automatic, joint pulling uses also the joint injectivity
of a stage. Then pull back by the inner scalar.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades

open Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p q : Lamps M} {S : Shades p q}

def inner (S : Shades p q) (a : Scalars p) (P : Plate q) : Plate p :=
  fun i A => (S i).inside (a i) (P.cut i A)

variable {a : Scalars p}
variable {P Q R T R' T' : Plate q} {x y w : Qty} {k n : ℕ}

section
variable (H : S.Sound s) (ha : ∀ᶠ i in s.U.f, (p i).Inner (a i))
include H ha

lemma Sound.inner_ordLE (h : OrdLE s x P Q) :
    OrdLE s x (S.inner a P) (S.inner a Q) := by
  intro A m hm
  refine (tendsto_congr' ?_).mpr (h A m hm)
  filter_upwards [H,ha] with i hi hai
  exact congrArg (· / _) (hi.cost_inside hai ..)

lemma Sound.inner_bound {δ} (h : OrdLEUpTo s x P Q δ) :
    OrdLEUpTo s x (S.inner a P) (S.inner a Q) δ := by
  intro A m hm
  filter_upwards [H,ha,h A m hm] with i hi hai hδ
  exact le_trans (congrArg (· / _) (hi.cost_inside hai ..)).le hδ

variable [ShadeTools] {E : Battery M}

lemma Sound.inner_ordPay {Y} {f : StepOp Y E}
    (h : OrdPay s x P Q f) : OrdPay s x (S.inner a P) (S.inner a Q) f := by
  intro A m hm hf
  refine (tendsto_congr' ?_).mpr (h A m hm hf)
  filter_upwards [H,ha] with i hi hai
  simp only [StepOp.push, StepOp.spin, Plate.wr, Plate.cut, inner, hi.wr_inside hai,
    hi.push_inside hai, hi.cost_inside hai]

lemma Sound.inner_generate {Y : Fin n → I → Tokens} {f : ∀ j, StepOp (Y j) E}
    (h : Generate s x P Q f) : Generate s x (S.inner a P) (S.inner a Q) f := by
  intro A m hm hf
  refine (tendsto_congr' ?_).mpr (h A m hm hf)
  filter_upwards [H,ha] with i hi hai
  simp only [StepOp.push, StepOp.spin, Plate.wr, Plate.cut, inner, hi.wr_inside hai,
    hi.push_inside hai, hi.sup_inside hai, hi.cost_inside hai]

lemma Sound.inner_joint {Y : Fin n → I → Tokens} {f : ∀ j, StepOp (Y j) E}
    (h : JointPull s y P Q f) (h' : JointPull s y (p := q) ⊥ ⊥ f) :
    JointPull s y (S.inner a P) (S.inner a Q) f := by
  intro A m hm hf
  have hunit i : 0 ≤ s.unit m i :=
    (Finset.prod_pos (fun _ _ => (s.s i).pos _)).le
  have t := Tendsto.add (h A m hm hf) (h' A m hm hf)
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun i => div_nonneg (Lamp.Shade.cost_nonneg ..) (hunit i)) ?_
  filter_upwards [H,ha] with i hi hai
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (hunit i)
  have bot (B) : (⊥ : Plate q).cut i B = ⊥ := rfl
  simp only [StepOp.pull, StepOp.spin, Plate.wr, bot, ShadeTools.wr_bot hi.narrow]
  simp only [Plate.cut, inner, hi.wr_inside hai]
  exact hi.cost_joint hai (fun j => (f j).act i (A i) (A i ∪ Y j i))
    (fun j => Q.wr i (A i ∪ Y j i) (E i)) _

lemma Sound.inner_jointRaise {Y : Fin k → I → Tokens}
    (h : StrongJointRaise s x y P Q R T Y) :
    JointRaise s x y (S.inner a P) (S.inner a Q) (S.inner a R) (S.inner a T) Y := by
  obtain ⟨E,f,he,hp,hj,hj'⟩ := h
  exact ⟨E,f,he,fun j => H.inner_ordPay ha (hp j),H.inner_joint ha hj hj'⟩

lemma Sound.inner_peels (h : StrongPeels s x y P Q R T R' T' w k n) :
    Peels s x y (S.inner a P) (S.inner a Q) (S.inner a R) (S.inner a T)
      (S.inner a R') (S.inner a T') w k n := by
  intro Y hY hdisj
  obtain ⟨hj,hg⟩ := h Y hY hdisj
  refine ⟨H.inner_jointRaise ha hj,fun j => ?_⟩
  obtain ⟨E,f,he,hgen,hp⟩ := hg j
  exact ⟨E,f,he,H.inner_generate ha hgen,fun t => H.inner_ordPay ha (hp t)⟩

omit H ha [ShadeTools] in
private lemma le_eventually {U V : Plate p}
    (h : ∀ᶠ i in s.U.f, ∀ A, U.cut i A ≤ V.cut i A) :
    OrdLE s x U V := by
  intro A m _
  refine (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [h] with i hi
  rw [Lamp.Shade.cost_of_le _ (hi _), zero_div]

lemma Sound.inner_squeeze (h : Stage s x y P Q) :
    Squeeze s x y (S.inner a P) (S.inner a Q) := by
  induction h with
  | @top _ _ P =>
    let L : Plate p := fun i A => (S i).lift (P.cut i A)
    refine .mono (le_eventually (Eventually.of_forall (fun _ _ => le_rfl)))
      (.push (P := L) a (ha.mono fun _ h => h.1) .top) (le_eventually ?_)
    filter_upwards [H] with i hi A
    exact (congrArg (Mor.push _) (show ⊤ = _ from hi.matches_top _)).le
  | bot =>
    refine .mono (le_eventually ?_) .bot
      (le_eventually (Eventually.of_forall (fun _ _ => le_rfl)))
    filter_upwards [H,ha] with i hi hai A
    exact (hi.inside_bot hai _).le
  | mono hr _ hs ih =>
    exact .mono (H.inner_ordLE ha hr) ih (H.inner_ordLE ha hs)
  | limit R T hr hs _ ih =>
    exact .limit (fun δ => S.inner a (R δ)) (fun δ => S.inner a (T δ))
      (fun δ hδ => H.inner_bound ha (hr δ hδ)) (fun δ hδ => H.inner_bound ha (hs δ hδ)) ih
  | raisePack k hw h _ ih =>
    exact .raisePack k hw (fun Y hY => H.inner_jointRaise ha (h Y hY)) ih
  | peelPack k n hw h _ ih =>
    exact .peelPack k n hw (H.inner_peels ha h) ih

end

variable [ShadeTools]

lemma Sound.squeeze (H : S.Sound s) (hinner : ∀ᶠ i in s.U.f, ∃ u, (p i).Inner u)
    {U V} (hp : S.Matches s U P) (hq : S.Matches s V Q) (h : Stage s x y P Q) :
    Squeeze s x y U V := by
  classical
  let a : Scalars p := fun i => if hi : ∃ u, (p i).Inner u then hi.choose else (p i).τ
  have ha : ∀ᶠ i in s.U.f, (p i).Inner (a i) := by
    filter_upwards [hinner] with i hi
    simpa only [a, dite_eq_left hi] using hi.choose_spec
  refine .mono (le_eventually ?_)
    (.pull a (ha.mono fun _ hai => hai.1) (H.inner_squeeze ha h)) (le_eventually ?_)
  · filter_upwards [H,ha,hp] with i hi hai hpi A
    exact (show _ = _ from hpi A).le.trans (hi.pull_inside hai _).ge
  · filter_upwards [H,ha,hq] with i hi hai hqi A
    exact (hi.pull_inside hai _).le.trans (show _ = _ from hqi A).ge

/-- Regularity ascends from the narrow lamp if its stretching
uses the stage criterion, and with freeness in the wide lamp. -/
theorem Agrees.regular {D ι : Type} [AddCommGroup D] {g : Heading D ι}
    {d : Duplex p D} {e : Duplex q D} (h : S.Agrees s d e)
    (hinner : ∀ᶠ i in s.U.f, ∃ u, (p i).Inner u)
    (hf : ∀ x b, d.zone x b → ∀ c, OrdFree s x (d.cut b c))
    (hr : e.Regular s g)
    (stage : ∀ x b, e.zone x b → ∀ y, s.F.White y → x ≤ y → ∀ c,
      Stage s x y (e.cut b c) (e.cut b c)) :
    d.Regular s g where
  toRates := h.rates hr.toRates
  sales := h.sales hf hr.sales
  stretch := by
    intro x b hx y hy le
    rw [h.zone] at hx ⊢
    exact ⟨(hr.stretch x b hx y hy le).1, fun c =>
      h.sound.squeeze hinner (h.cuts ..) (h.cuts ..) (stage x b hx y hy le c)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades
