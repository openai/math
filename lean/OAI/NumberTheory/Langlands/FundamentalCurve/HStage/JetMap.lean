module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
import OAI.NumberTheory.Langlands.ATBasic

/-! # Natural transformations of jets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

section
variable {w w' : ℝ} {a b a' b' : Profile G}

/-- Transformation induced by a grade arrow. -/
def IsJetMap (f : Mor ((T.slots l).grade w a b).obj ((T.slots l).grade w' a' b').obj)
    (α : AT (S.jet T l s w a b).c (S.jet T l s w' a' b').c) : Prop :=
  ∀ X, α.app (S.F.bundle X).obj ≫ₐ S.jetBase T l s w' a' b' X =
    S.jetBase T l s w a b X ≫ₐ (T.F.bundle X).obj ◁ₐ f

/-- Extend a grade arrow to a transformation of jets when possible. -/
@[no_expose] def jetMap
    (f : Mor ((T.slots l).grade w a b).obj ((T.slots l).grade w' a' b').obj) :
    AT (S.jet T l s w a b).c (S.jet T l s w' a' b').c :=
  open Classical in if h : ∃ α, S.IsJetMap T l s f α then h.choose else 0

variable {S T l s} in
theorem IsJetMap.jetMap {f : Mor ((T.slots l).grade w a b).obj
    ((T.slots l).grade w' a' b').obj} {α} (h : S.IsJetMap T l s f α) :
    S.IsJetMap T l s f (S.jetMap T l s f) := by
  have h' : ∃ α, S.IsJetMap T l s f α := ⟨_,h⟩
  rw [HStage.jetMap, dite_eq_left h']
  exact h'.choose_spec

/-- Restriction on jets. -/
def jetRes (w) (a b a' b') :
    AT (S.jet T l s w a b).c (S.jet T l s w a' b').c :=
  S.jetMap T l s ((T.slots l).gres w a b a' b')

/-- Radix on jets. -/
def jetRad (p : Nat.Primes) (w w') (a b) :
    AT (S.jet T l s w a b).c (S.jet T l s w' a b).c :=
  S.jetMap T l s ((T.slots l).grad p w w' a b)

end

/-- Basic jet laws. -/
structure JetLaws : Prop where
  slots : T.HasSlots l
  hasJet {w a b} : (T.slots l).GOK w a b → S.HasJet T l s w a b
  res {w a b a' b'} : (T.slots l).GOK w a b → (T.slots l).GOK w a' b' →
    a' ≤ a → b' ≤ b →
    S.IsJetMap T l s ((T.slots l).gres w a b a' b') (S.jetRes T l s w a b a' b')
  rad {p w v a b} : (T.slots l).GOK w a b → p ∈ t.uses → w ≤ v →
    S.IsJetMap T l s ((T.slots l).grad p w v a b) (S.jetRad T l s p w v a b)
  spectator {w a b} : (T.slots l).GOK w a b → ∀ X : W.N,
    Nonempty (AI
      ((tLeft (S.F.bundle X).obj).seq (S.jet T l s w a b).c)
      ((S.jet T l s w a b).c.seq (tLeft (T.F.bundle X).obj)))

/-- Short exact sequences for refinement. -/
structure ExactJetLaws : Prop extends S.JetLaws T l s where
  exact {w a b c} : (T.slots l).GOK w a b → (T.slots l).GOK w b c →
    ∀ X, ShortExactA ((S.jetRes T l s w b c a c).app X)
      ((S.jetRes T l s w a c a b).app X)

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
