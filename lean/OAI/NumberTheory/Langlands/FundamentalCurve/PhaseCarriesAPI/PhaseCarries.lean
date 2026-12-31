module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Carrying horizontal cuts along matching motions
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class PhaseCarriesAPI : Prop where
  carries
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {R : Arith} [R.Ambient] [R.IsDense] {P : PrimePlaces R}
    {S : Arith} [S.Ambient] [S.IsDense] {Q : PrimePlaces S}
    {L L' : ℝ} {t : Tape P L} {t' : Tape Q L'}
    {l : t.Label G} {l' : t'.Label G}
    {m : PrimeMotion P G} {m' : PrimeMotion Q G}
    {f : Map R S} (hs : f.Strong)
    (hl : l.Phase m) (ht : t.Full) (hl' : l'.Phase m') (ht' : t'.Full)
    (hp : ∀ a, f.place (P.place a) = Q.place a)
    (hr : m.retained = m'.retained)
    (hm : ∀ {a}, a ∈ m.retained → ∀ e, m.h a (f.eval _ _ e) = m'.h a e) :
    hs.wireEmb.Carries m.D m'.D

end OAI.NumberTheory.Langlands.FundamentalCurve
