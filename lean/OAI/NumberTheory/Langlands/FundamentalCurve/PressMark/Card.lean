module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.Iso.BasedIso

/-!
# Jet functors and point width for §§10–11

Statement level. Paper 2 fc:orb:jet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}

omit [R.NeutralTensor] in section

/-- Profile endpoints and width for an invariant broad grade. -/
structure Step (l : t.Label G) (K : Subgroup (TimeGroup G)) (w : ℝ) (a b : Profile G) :
    Prop where
  le : a ≤ b
  lo : l.Regular a
  hi : l.Regular b
  lo_inv : ∀ z ∈ K, a.right z = a
  hi_inv : ∀ z ∈ K, b.right z = b
  broad : b.mass < w

def shadow (l : t.Label G) (s : Sample P G)
    (b : Profile G) (X : R.Bundle) (Y : X.Cut) (w : ℝ) :
    (X.tensor (l.slots.slot w b)).Cut :=
  (X.gen ◁ₐ (t.T w).map _ (l.eval w b)).push ((Jet.jetSource l).sections s w X Y)

/-- Ambient slots and meaning of the seed jet.
`limit` with `rad` expresses the section limit. -/
structure Seeds (l : t.Label G) (s : Sample P G) : Prop where
  valid : l.SlotValid l.slots l.eval l.boxMap
  broad {b w} : l.Regular b → b.mass < w → l.slots.OK w b
  box (B : Box L) {w b} (ok : l.slots.OK w b) (le : b ≤ B.profile)
      (X : R.Bundle) (Y) (hy : s.Core X Y) :
    l.seedJet s w b X Y =
      (X.gen ◁ₐ (t.S B w).map _ (l.boxMap B w b)).push (Jet.slotJet l s B w X Y)
  incl {b w} : l.slots.OK w b → b.mass < w → ∀ X Y, s.Code X Y →
    shadow l s b X Y w ≤ l.seedJet s w b X Y
  limit {b} (hb : l.Regular b) (X Y) (hy : s.Code X Y) :
    Tendsto (fun w => dist (shadow l s b X Y w) (l.seedJet s w b X Y)) atTop (𝓝 0)
  rad {b w u p} : l.slots.OK w b → p ∈ t.uses → w ≤ u →
    let f := (l.slots.slot w b).map _ (l.slots.rad p w u b)
    f.IsIso ∧ ∀ X Y, s.Core X Y →
      (X.gen ◁ₐ f).pull (l.seedJet s u b X Y) = l.seedJet s w b X Y
  /-- Thin approximation on cuts (here with pointwise thin hypothesis). -/
  thin {X Y} : s.Core X Y → ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ k : ℝ, 0 < k ∧
      ∀ {w a b z}, l.slots.GOK w a b → b.mass < w → (b-a).Thin U k z →
        dist (l.gradeJet s w a b X Y)
          ((tRight (l.slots.grade w a b).gen).sub (s.act X z Y)) ≤
          t.mult * (b-a).mass * ε

end

/-- Horizontal slots and grades.

`grade w 0 b` as another presentation of the slot itself, via the grade inclusion.
-/
structure Card (T : HStage R W) (l : t.Label G) (s : Sample P G)
    (K : Subgroup (TimeGroup G)) : Prop where
  horizontal : T.Horizontal s
  ok {w b} : l.Regular b → (∀ z ∈ K, b.right z = b) → b.mass < w → (T.slots l).OK w b
  valid : T.SlotValid l (T.slots l) (T.eval l) (T.realizeSlot l)
  quotient {w b} : (T.slots l).OK w b → b.mass < w → ∀ n : W.OK (t.T w),
    (T.eval l w b n).Epic ∧ ∃ p : (T.F.bundle n.inN).Cut, (T.F.bundle n.inN).Rational p ∧
      (T.eval l w b n).ker = (T.F.bundle n.inN).sat p ∧
      T.realize.cut p = l.kernel w b
  g_rank {w a b} : (T.slots l).GOK w a b →
    ((T.slots l).grade w a b).rank = t.mult * (b.mass - a.mass)
  g_realize {w a b} : (T.slots l).GOK w a b →
    (T.realizeGrade l w a b).IsIso ∧
      T.realize.c.map ((T.slots l).inc w a b) ≫ₐ T.realizeSlot l w b =
        T.realizeGrade l w a b ≫ₐ l.slots.inc w a b
  g_slot {w b} : (T.slots l).OK w b → ((T.slots l).inc w 0 b).IsIso
  steps {w a b} : Step l K w a b → (T.slots l).GOK w a b

/-- From source `S`, to target `T`, all grades in scope on `T`. -/
structure Drop (S T : HStage R W) (l : t.Label G) (s : Sample P G) : Prop
    extends S.ExactJetLaws T l s, S.MoverLaws T l s where
  /-- Rank and degree. -/
  payments {w a b} (ok : (T.slots l).GOK w a b) (M : S.H.C) :
    let D := (T.slots l).grade w a b
    let N := (S.jet T l s w a b).c M
    T.H.rk N = D.rank * S.H.rk M ∧
      T.H.deg N = D.deg * S.H.rk M + t.mult * (b.moment - a.moment) * S.H.deg M
  /-- Functor applied to a code, fiber stated in `hasJet`. -/
  sat {w a b} (ok : (T.slots l).GOK w a b) {X} (p) (hp : (S.F.bundle X).Rational p) :
    let R' := (T.F.bundle X).tensor ((T.slots l).grade w a b)
    let q := S.jetCut T l s w a b p
    R'.Rational q ∧
      (S.jetBase T l s w a b X).push
        ((S.jet T l s w a b).c.sub ((S.F.bundle X).sat p)) = R'.sat q
  /-- So relations of restriction maps (tested on wires) are inherited by jets. -/
  determined {w u a b c d} : ∀ (α β : AT (S.jet T l s w a b).c (S.jet T l s u c d).c),
    (∀ X, α.app (S.F.bundle X).obj = β.app (S.F.bundle X).obj) → α = β
  /-- A radix gives the natural iso after point application. -/
  width (χ : PointFunctor T.H) :
    ∃ p ∈ t.uses, ∀ {w a b}, (T.slots l).GOK w a b → ∀ u, w ≤ u →
      ∀ M, (χ.F.map ((S.jetRad T l s p w u a b).app M)).IsIso

/-- Viewing `T` inside `S`. -/
structure Match (S T : HStage R W) (l : t.Label G) (s : Sample P G) : Prop where
  into : ∃ i : BasedMap T.F S.F, T.Over S i.toBasedTMap
  over (i : BasedMap T.F S.F) : T.Over S i.toBasedTMap →
    Nonempty (((i.seq S.realize).toBasedTMap).Iso T.realize.toBasedTMap)
  /-- From T to T: compatible with including the input to S and taking jets to T.
  From S to T: compatible with including the output to S. -/
  jets (i : BasedMap T.F S.F) (h : T.Over S i.toBasedTMap)
      {w a b} (ok : (T.slots l).GOK w a b) :
    (S.slots l).GOK w a b ∧
      T.JetPre T S l s i.toBasedTMap w a b ∧
      S.JetPost T S l s i.toBasedTMap w a b a b

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
