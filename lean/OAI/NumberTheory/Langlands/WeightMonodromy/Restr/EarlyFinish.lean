module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Early
public import OAI.NumberTheory.Langlands.AR.TraceRow

/-!
# From early kits to kits with traces
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

structure EarlySeries {V A G I Ω J : Type} [Fintype A] {n : I → ℝ} {e : V → I}
    (U : UFrame J) (r : ℝ) (W : World V A G) (P : V → PhaseData G) (B : Budget G)
    (L : Panel.Law Ω) (Z : J → AR.Ladder n Ω) (K : ∀ i, Kit ((Z i).R 0) e A G) : Prop where
  pos : 0 < r
  good i : (Z i).Good L
  valid : Kit.EarlyValid U.f K W r (fun i => (Z i).clock 0)
  wild v : PlaceDiagram.EarlyWild U.f (fun i => (K i).loc v) W v (P v) r
  bounded : Kit.EarlyBounded U.f K W r B

namespace EarlySeries

variable {V A G I Ω J : Type} [Fintype A] {n : I → ℝ} {e : V → I}
    {U : UFrame J} {r : ℝ} {W : World V A G} {P : V → PhaseData G} {B : Budget G}
    {L : Panel.Law Ω} {Z : J → AR.Ladder n Ω} {K : ∀ i, Kit ((Z i).R 0) e A G}

structure Finish (_ : EarlySeries U r W P B L Z K) where
  ladder : AR.Ladder n Ω
  kit : Kit (ladder.R 0) e A G
  good : ladder.Good L
  valid : kit.Valid W (ladder.clock 0)
  wild v : (kit.loc v).Wild W v (P v) 1
  bounded : kit.Bounded W B
  trace x : AR.TraceLadder U (fun _ => r⁻¹) Z (fun i => (K i).row x) ladder (kit.row x)
  emit x v s w J a b :
    (((kit.loc v).emit s w J x).seg a b).range =
      (trace x).base.win (e v) a b (fun i => ((((K i).loc v).emit s w J x).seg a b).range)

end EarlySeries

def EarlyFinishThm : Prop :=
  ∀ {V A G I Ω J : Type} [Fintype A] {n : I → ℝ} {e : V → I}
    {U : UFrame J} [U.CI] {r : ℝ} {W : World V A G} {P : V → PhaseData G} {B : Budget G}
    {L : Panel.Law Ω} {Z : J → AR.Ladder n Ω} {K : ∀ i, Kit ((Z i).R 0) e A G}
    (h : EarlySeries U r W P B L Z K), Nonempty h.Finish

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
