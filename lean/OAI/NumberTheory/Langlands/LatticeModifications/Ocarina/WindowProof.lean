module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.WindowLaw.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FullPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI
import OAI.NumberTheory.Langlands.Low.PassiveStep
import OAI.NumberTheory.Langlands.Low.WindowDeploy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Windowed admissibility -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open Law ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [NeutralTensor R] [SlopeTensor R] (v : R.Place) [v.Central]

local notation "E" => Low.eval v.formalN

private def cut (d) (X : v.Tors) (a : R.N) :
    Mor (v.nTors X a) (X ⊗ₒ E d a) := v.forget X ◁ₐ v.cutTail d (R.nObj a)

private theorem cut_iso {d} {X : v.Tors} (hx : v.Killed (max d 0) (v.forget X)) (a : R.N) :
    (cut v d X a).IsIso :=
  v.torsSub.incl_faithful.of_map_isIso
    (((v.isTail_cut d (R.nObj a)).tensor_left (v.forget X)).isIso (hx.tensor_right _))

private theorem cut_nat (d) {X Y : v.Tors} (g : Mor X Y) {a b} (f : Mor a b) :
    cut v d X a ≫ₐ g ⊗ₐ (E d).map f = v.nTors.map g f ≫ₐ cut v d Y b := by
  change (v.forget X ◁ₐ v.cutTail d (R.nObj a)) ≫ₐ
    v.forget.map g ⊗ₐ (v.tail d).map (R.nObj.map f) =
    v.forget.map g ⊗ₐ R.nObj.map f ≫ₐ v.forget Y ◁ₐ v.cutTail d (R.nObj b)
  rw [tMap_seq_tMap,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid,v.cutTail_nat]

variable [PortCriterion] (cmp : R.based.EvalComparison)
    (e : v.Eval)
    (eval : ∀ w, R.unbase.place w = v → ∃ e' : w.Eval, ∀ X, e'.len X = e.len (R.unbase.c X))

private def good (d : ℝ) (X : v.Tors) : Prop :=
  Based (v.forget X) ∧ v.Killed (max d 0) (v.forget X)

include cmp eval

private theorem year {d} {X Y : v.Tors} (hx : good v d X) (hy : good v d Y) :
    Pairs (E d).toAF (evlen e.asLocal) X Y := by
  change Pairs _ e.length X Y
  intro n g
  let p : Fmt v.Tors (Fin n) := ⟨X,Y,g⟩
  convert based_port cmp e eval p hx.1 hy.1 using 1
  funext q
  rw [← e.length.rk_epic_seq (cut_iso v hx.2 q.src).epic,
    ← e.length.rk_seq_monic (Fmt.pair _ _ _) (cut_iso v hy.2 q.tgt).monic]
  apply congrArg
  change _ = (∑ i, v.nTors.map (g i) (q.arr i)) ≫ₐ _
  rw [Mor.seq_sum,Mor.sum_seq]
  simp only [cut_nat]

private theorem passive [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    {I : Type} (U : UFrame I) [Subsingleton (Eval (U.evalLimit e.asLocal))]
    {d} (hd : 0 < d) :
    (Low.port
      (U.lowSpool e.asLocal (SpoolData.length _) v.formalN (v.evlen_formalN e.asLocal))
      hd).active.Rote (U.spoolDiagonal _) := by
  refine Low.passive_step U _ _ _ _ hd (good v d) ?_ ?_ ?_ (year v cmp e eval)
  · intro X Y f m y
    have k : (v.forget.map f).Monic := v.torsSub.incl_exact.map_monic m
    exact ⟨y.1.of_mono k, y.2.of_monic k⟩
  · intro X Y x y
    exact ⟨x.1.add y.1, x.2.bip y.2⟩
  · intro X
    exact ⟨(Based.neutral X).of_epi (v.cutTail_epic d _), v.killed_tail_max d (R.nObj X)⟩

omit cmp eval

public theorem window_law [RichAPI] [CompassAPI]
    (pull : ∀ {R S : Arith} (m : Map R S) {v w}, m.place v = w → ∀ e : w.Eval,
      ∃ e' : v.Eval, ∀ X, e'.len X = e.len (m.c X)) : WindowLaw where
  passive := by
    intro _ _ B _ _ _ v _ e I U _ d hd
    have := richBase B
    have := RichAPI.ready B.R
    exact passive v (CompassAPI.comparison _).eval e (fun _ h => pull _ h e) U hd
  rote g _ hd h := g.rote hd h

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
