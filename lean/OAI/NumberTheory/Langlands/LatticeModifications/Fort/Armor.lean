module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury.CandelWide
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Wide horizontal armor

On the wide station, both low (= deep) and high of the lift of a
horizontal candle are images of salable cuts. Hence they are free,
by the same sleeve that takes care of the vertical coupons. And the
scalar at depth equal to the gap in windows has kernel exactly deep
(by flat profile on the gadget).
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open CategoryTheory.Langlands

open Supply PIT
open scoped Ac

private lemma flat_range {N C : Ac} [Tensor N]
    [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
    (g : Gadget N C) {d : ℝ} (pos : 0 ≤ d) (le : d ≤ g.W) (X : N) :
    (tau d (g.ev X)).range = (tau (g.W - d) (g.ev X)).ker := by
  have pos' := sub_nonneg.mpr le
  apply (len_faithful C).sb_eq
  · rw [Mor.range_le_ker_iff, ← tau_add pos pos', add_sub_cancel, killed_iff_tau.mp (g.killed X)]
  · have := (len C).balanced_of_tau
    rw [tau_range, tau_ker, (len C).sb_D, (len C).sb_K, g.len_ev,
      g.h, min_eq_left le, max_eq_left pos, g.h,
      min_eq_left (sub_le_self _ pos), max_eq_left pos', sub_mul]

section

variable {B : Bench} {p : Lamp B} {h : Holder p} (s : Custodian.Sleeve h)

include s

private lemma low_show (X : B.N) :
    h.showCut ((tau h.width (h.c.ev X)).push ⊤) = p.deep (p.eval X) := by
  rw [s.valid.push _ (h.shelf.top X), s.valid.top, s.alpha, Mor.push_top]
  rfl

lemma inner (le : h.width ≤ h.g.W) : ∃ a, p.Inner a := by
  refine ⟨_, s.valid.compat (h.g.W - h.width), ?_⟩
  intro X
  let a := h.g.W - h.width
  have e := s.valid.pull a (h.shelf.bot X)
  rw [s.valid.bot, Mor.pull_bot, Mor.pull_bot] at e
  refine e.symm.trans (?_ : h.showCut (X := X) _ = _)
  rw [← low_show s X]
  apply congrArg h.showCut
  rw [Mor.push_top]
  exact (flat_range h.g h.pos.le le X).symm

private lemma freeTop (X : B.N) : p.Free (X := X) ⊤ := by
  rw [← s.valid.top X]
  exact s.free (h.shelf.top X)

private lemma freeLow (X : B.N) : p.Free (p.deep (p.eval X)) := by
  rw [← low_show s X]
  exact s.free (s.valid.sal_push _ (h.shelf.top X))

private lemma freeHigh {X Y : B.N} (f : Mor X Y) :
    p.Free (p.deep (p.eval Y) ⊔ (p.eval.map f).range) := by
  have lo := s.valid.sal_push h.width (h.shelf.top Y)
  have hi := h.shelf.map f (h.shelf.top X)
  have e := s.free (h.shelf.sup lo hi)
  rw [s.valid.sup lo hi, low_show s Y, s.valid.map f (h.shelf.top X),
    s.valid.top, Mor.push_top] at e
  exact e

end

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {x : Costume E S}
  {v : x.View} {p : Lamp x.B} {h : Holder p} {u : p.Shade (x.lamp v)}

theorem free (s : Custodian.Sleeve h) (hu : u.Sound)
    (r : x.Treasury) (m c k A) :
    p.Free (((r.torch v).wide u).cut m c k A) := by
  cases k
  · by_cases z : c = 0
    · simp only [XP.Torch.wide, z, ite_false, ite_true, Bool.false_eq_true]
      exact freeTop s _
    · rw [Costume.Treasury.wide_high hu _ _ z]
      exact freeHigh s _
  · exact freeLow s _

open Filter Lander Costume Yearly

variable {I : Type} {T : Theme I} {R : Run E T} {U : UFrame I}

/-- Fund both narrow and wide on the same year. -/
theorem armor [ShadeTools] (peel : XP.Peeling)
    (ground : R.Ground)
    {r : R.actor.Treasuries}
    (sound : ∀ᶠ i in U.f, (r i).Sound)
    {sh : ∀ i, (R.pay i).lamp.Shade (R.years i).lamp}
    (shade : ∀ᶠ i in U.f, (sh i).Sound)
    {n d F m a}
    (age : R.years.Age U R.buttons n d F m)
    (lit : (r.narrow R.views).LitUp U F a m (F.light n)) :
    (r.narrow R.views).Funds U F a m R.buttons n d ∧
    ((r.narrow R.views).wide sh).Funds U F a m R.buttons n d := by
  have narrow : (r.narrow R.views).Funds U F a m R.buttons n d :=
    ⟨age, lit, age.aboard, age.floor, sound.mono fun i h => h.joins _ _ _⟩
  refine ⟨narrow, narrow.wide ?_ (ground.aboard age) (ground.floor _ _) shade ?_ ?_⟩
  · intro w c live y hy le
    exact peel age.aboard age.lamp rfl rfl rfl lit.pos lit.unary lit.pledge live hy le
  · exact .of_forall fun i => inner (ground.sleeve i)
      (((ground.width i).le.trans (ground.le i)).trans (ground.high i).ge)
  · intro w c _ k A _ _
    exact shade.mono fun i h => free (ground.sleeve i) h _ _ _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
