module

public import OAI.NumberTheory.Langlands.PointPersistence
public import OAI.NumberTheory.Langlands.FundamentalCurve.FactorDeck
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SoundDown
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.FundamentalCurve.Slant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapMove
import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Voyages

Inclusions of horizontal categories across ambient extension;
equivariance, answer compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve WireClass Topology
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {D : R.wires.SubRightAct G} {E : S.wires.SubRightAct H}
  {m : Map R S} (h : m.Strong)

abbrev Ship (D : R.wires.SubRightAct G) (E : S.wires.SubRightAct H) (h : m.Strong) :=
  BasedMap (all.deck D.sub).F (h.neutral.seq (all.deck E.sub).F)

def Sound (i : Ship D E h) : Prop :=
  ∀ {X : R.N} (p : (all.board D.sub X).Cut),
    all.showCut E.sub (X := h.neutral X) (i.cut p) = h.wireEmb (all.showCut D.sub p)

variable (b : D.Bright) (c : E.Bright)

include b c in
theorem exists_sound [R.Coherent] [S.Coherent] [BasedLiftAPI false]
    (mvs : h.wireEmb.Maps D.sub E.sub) :
    ∃ i : Ship D E h, Sound h i := by
  obtain ⟨i,hi⟩ := slant (all.deck D.sub).realize h.neutralBased
    ((all.deck E.sub).realize.restrict h.neutral)
    b.valid.cutExact h.d c.valid.cutExact b.valid.generates (by simp)
    (by
      intro X p
      exact ⟨all.own E.sub (X := h.neutral X) (h.wireEmb (all.showCut D.sub p)),
        c.show_own (X := h.neutral X) (p := h.wireEmb (all.showCut D.sub p)) (mvs (b.has p))⟩)
  exact ⟨i,fun p ↦ hi p⟩

structure Voyage (D : R.wires.SubRightAct G) (E : S.wires.SubRightAct H)
    (h : m.Strong) : Prop where
  left : D.Structured
  right : E.Structured
  b : D.Bright
  c : E.Bright
  moves : h.wireEmb.Maps D.sub E.sub

namespace Voyage

variable {h} (j : Voyage D E h) {X} {p q : R.wires.pred X}

include j

theorem start (x : Point S) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    D.wspGap (D.restrictSpec (x.restrict m)) p q =
    E.wspGap (E.restrictSpec x) (h.wireEmb p) (h.wireEmb q) := by
  rw [j.left.restrict_gap _ hp hq,j.right.restrict_gap _ (j.moves hp) (j.moves hq)]
  have := h.neutralBased.spGap_cut h.neutralBased.ranked x
    (j.left.visible hp) (j.left.visible hq)
  exact this

theorem gap (x : E.Spec) (hp : D.sub.mem p) (hq : D.sub.mem q) :
    D.wspGap (D.pullSpec E m x) p q = E.wspGap x (h.wireEmb p) (h.wireEmb q) := by
  rw [pullSpec,j.start _ hp hq,j.right.restrict_lift]

theorem ambient (x : Point S) :
    D.pullSpec E m (E.restrictSpec x) = D.restrictSpec (x.restrict m) := by
  apply j.left.gap_ext
  intro _ _ _ hp hq
  rw [j.start _ hp hq,j.gap _ hp hq]

variable {i : Ship D E h}

theorem descend (s : Sound h i) (hp : D.sub.mem p) :
    i.cut (D.descend p) = E.descend (h.wireEmb p) := by
  apply (all.display E.sub (X := h.neutral X)).injective
  have a : all.showCut D.sub (X := X) (D.descend p) = p := j.left.descend_spec hp
  have b : all.showCut E.sub (X := h.neutral X) (E.descend (h.wireEmb p)) = h.wireEmb p :=
    j.right.descend_spec (j.moves hp)
  erw [s, a, b]

theorem pull (s : Sound h i) :
    D.pullSpec E m = Point.restrict i.toMap := by
  funext x
  apply j.left.gap_ext
  intro X p q hp hq
  rw [j.gap _ hp hq]
  have u := i.spGap_cut i.ranked x
    (j.left.descend_visible hp) (j.left.descend_visible hq)
  rw [j.descend s hp,j.descend s hq] at u
  exact u.symm

variable [R.Coherent] [S.Coherent]

theorem answer {x : E.Spec} (a : D.Answer (D.pullSpec E m x) p q) :
    E.Answer x (h.wireEmb p) (h.wireEmb q) where
  has := j.moves a.has
  clear := by
    have : (S.ofN (h.neutral X)).d (h.wireEmb q) = (R.ofN X).d q :=
      h.neutralBased.d_cut h.d _
    exact this.trans a.clear
  zero := by
    have hq := j.left.clear_mem a.clear
    exact ((congrArg₂ (· + ·) (j.gap x a.has hq) (j.gap x hq a.has)).symm.trans a.zero)

theorem wsp_of (x : D.Pt) (y : E.Pt) (e : D.pullSpec E m y = x) (hp : D.sub.mem p) :
    E.wsp y (h.wireEmb p) = h.wireEmb (D.wsp x p) :=
  (j.right.answer j.c y (j.moves hp)).unique j.c.toBody (j.answer (by rw [e]; exact j.left.answer j.b x hp))

variable [IntervalAPI] [BasedLiftAPI false]

theorem spec {f : G →* H} (k : h.wireEmb.Carries D (E.comp f)) :
    D.SpecPull E h f := by
  obtain ⟨i,s⟩ := exists_sound h j.b j.c j.moves
  refine {
    carries := k
    ambient := j.ambient
    generic := by
      rw [j.pull s]
      exact Point.isGeneric_iff.mp (Point.isGeneric_generic.restrict _)
    continuous := by rw [j.pull s]; exact Point.continuous_restrict _
    surjective := by rw [j.pull s]; exact j.left.lift _
    gap := fun y _ _ _ hp hq ↦ (j.gap y hp hq).symm
    wsp_of := fun x y e _ _ hp ↦ j.wsp_of x y e hp
    equivariant := ?_
  }
  intro z x
  apply j.left.gap_ext
  intro X p q hp hq
  rw [j.gap _ hp hq, j.b.gap_act _ _ hp hq, j.c.gap_act _ _ (j.moves hp) (j.moves hq),
    ← eval_comp, ← eval_comp, k.eval z hp,k.eval z hq,
    j.gap _ (D.eval_mem z p) (D.eval_mem z q)]

end Voyage

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
