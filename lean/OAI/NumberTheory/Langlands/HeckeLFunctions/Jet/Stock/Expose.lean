module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Load
public import OAI.NumberTheory.Langlands.BatteryArrow
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Graph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Evaluating across jet action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

theorem Law.monotone (l : s.Law m) : Monotone (s.enter (X := X)) := by
  intro p q h
  rw [← inf_eq_left, ← l.inf, inf_eq_left.mpr h]

/-- Chosen readout (specified for rational generics). -/
def expose (s : Stock P H) (A : R.Bundle) (e : Mor A.gen (P.bundle X).gen) :
    Mor (s.D.mid A.obj) (s.high X) :=
  Classical.epsilon (s.D.Evaluation A (P.bundle X) e)

variable {A B : R.Bundle} {e : Mor A.gen (P.bundle X).gen} {g : Mor B.gen (P.bundle Y).gen}
  {f : S.A X Y} {L : S.sys.Loader S.sys H}

theorem Law.eval (l : s.Law m) (re : A.Rat (P.bundle X) e) :
    s.D.Evaluation A (P.bundle X) e (s.expose A e) :=
  Classical.epsilon_spec (l.toLaw.evaluation re)

variable (l : s.Law m) (ld : s.Loaded L)
    (re : A.Rat (P.bundle X) e) (rg : B.Rat (P.bundle Y) g)
    (rf : (P.bundle X).Rat (P.bundle Y) (P.arr f))
    (i : Mor A.obj B.obj) (sq : e ≫ₐ P.arr f = A.map B i ≫ₐ g)
section
include l ld re rg rf i sq

theorem link :
    ∃ w : Mor _ (s.high (bip X Y)),
      w ≫ₐ s.high.map bip.fst = s.expose A e ∧
      w ≫ₐ s.high.map bip.snd = s.D.mid.map i ≫ₐ s.expose B g ∧
      s.enter w.range ≤ S.gph (tLeft H) (L.arr f) := by
  let v := s.D.pair (s.expose A e) (s.D.mid.map i ≫ₐ s.expose B g)
  let d := R.obj.iso (P.F.bipIso X Y)
  refine ⟨v ≫ₐ s.D.high.map d.inv, ?_, ?_, ?_⟩
  · have p : d.inv ≫ₐ (wb P).map bip.fst = bip.fst :=
      (R.obj.map_seq ..).symm.trans (congrArg R.obj.map (P.F.bipIso_inv_fst X Y))
    erw [Mor.seq_assoc, ← s.D.high.map_seq, p]
    simp [v, Drum.pair, Mor.add_seq, ← s.D.high.map_seq]
  · have p : d.inv ≫ₐ (wb P).map bip.snd = bip.snd :=
      (R.obj.map_seq ..).symm.trans (congrArg R.obj.map (P.F.bipIso_inv_snd X Y))
    erw [Mor.seq_assoc, ← s.D.high.map_seq, p]
    simp [v, Drum.pair, Mor.add_seq, ← s.D.high.map_seq]
  · rw [← L.graph, ld _ (by rw [P.graph, AF.rational_genGraph]; exact rf)]
    apply l.monotone
    erw [P.graph, AF.genGraph_pull, l.toLaw.jet_pull rf, ← Mor.push_le_iff,
      ← Mor.range_seq, Mor.seq_assoc, ← s.D.high.map_seq, d.inv_hom,
      s.D.high.map_aid, Mor.seq_aid]
    exact Drum.Evaluation.natural l.toLaw (l.eval re) (l.eval rg) rg i rf sq

theorem link_image :
    s.enter (s.expose A e).range ≤ S.pull (L.arr f) (s.enter (s.expose B g).range) := by
  obtain ⟨w,p,q,h⟩ := link l ld re rg rf i sq
  rw [← p, Mor.range_seq, l.map, S.sys.map_le_iff]
  have u : s.enter w.range ≤ S.sys.pre (H ◁ₐ bip.snd) (s.enter (s.expose B g).range) := by
    rw [← S.sys.map_le_iff, ← l.map, ← Mor.range_seq, q]
    exact l.monotone (Mor.range_seq_le ..)
  intro x hx
  have eq : (S.val (L.arr f)) (S.F.map (H ◁ₐ bip.fst) |>.act x) =
      (S.F.map (H ◁ₐ bip.snd)).act x := h hx
  change (S.val (L.arr f)) (S.F.map (H ◁ₐ bip.fst) |>.act x) ∈ (show Sb (S.F _) from s.enter (s.expose B g).range)
  rw [eq]
  exact u hx

end

include l ld re rg rf
theorem Reader.arrow {F} (r : s.Reader F) (i : Mor (C := R.B) A B)
    (sq : e ≫ₐ P.arr f = A.map B (R.obj.map i) ≫ₐ g) :
    r.read (A := A) (s.expose A e) ≫ₐ L.arr f = S.i.map (F.map i) ≫ₐ r.read (s.expose B g) := by
  obtain ⟨w,p,q,h⟩ := link l ld re rg rf _ sq
  erw [← p, ← r.pre, ← q, r.post, r.post]
  rw [← r.beam (A := A)] at h
  change (S.val (r.read w) ≫ₐ S.F.map (H ◁ₐ bip.fst)) ≫ₐ (S.val (L.arr f)) =
    S.val (r.read w) ≫ₐ S.F.map (H ◁ₐ bip.snd)
  apply Mor.ext; intro x
  simp only [Mor.seq_apply]
  exact h (show S.val (r.read (A := A) w) x ∈ _ from Mor.mem_range.mpr ⟨x,rfl⟩)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
