module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.FullCost

import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Nilpotence and full cost on representatives. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open scoped Topology ENNReal
open Filter
open Pulse

lemma range_comparison {C D : Ac} [Abel C] [Abel D] {F : AF C D} (h : F.Exact)
    {X Y : C} (f : Mor X Y) :
    Nonempty (IsoA (F f.range.obj) (F.map f).range.obj) := by
  rw [← h.sub_range]
  exact ⟨(h.leftExact.objComp_isIso _).iso⟩

variable {I : Type}
variable (g : PIT.Fog I)

/-- Period on representatives. -/
def raw : AT (AF.id g.sky) (AF.id g.sky) where
  app X := Ac.piMor fun i => (g.p i).τ.app (X i)
  natural f := Mor.pi_ext fun i => (g.p i).τ.natural (f.coord i)

lemma beat_raw (n : ℕ) (X : g.sky) (i : I) :
    (beat (raw g) n X).coord i = beat (g.p i).τ n (X i) :=
  Pulse.map_iter (Ac.eval g.C i) _ _

def AOut (n : ℕ) (X : g.sky) : Prop :=
  ∀ᶠ i in g.U.f, Out (g.p i).τ n (X i)

lemma raw_beat_eq (n : ℕ) (X : g.sky) :
    Out (raw g) n X ↔ ∀ i : I, Out (g.p i).τ n (X i) := by
  constructor
  · intro h i
    unfold Out at *
    rw [← beat_raw, h]; rfl
  intro h
  exact Mor.pi_ext fun i => (beat_raw g n X i).trans (h i)

variable {n : ℕ} {X Y Z : g.sky}

lemma aOut_of_out (h : Out (raw g) n X) : AOut g n X :=
  Eventually.of_forall ((raw_beat_eq g _ _).mp h)

lemma price_iso {i : I} {x y : g.C i} (e : IsoA x y) : price g i x = price g i y := by
  unfold price
  rw [Length.iso _ e]

lemma price_next (i : I) (X : g.sky) :
    price g i (X i) = g.cost X i + price g i (((raw g).app X).range.obj i) := by
  obtain ⟨e⟩ := range_comparison (Ac.eval_exact g.C i) ((raw g).app X)
  exact (price_depth g i (X i)).trans (congrArg (_ + ·) (price_iso g e).symm)

lemma fullCost_ses {f : Mor X Y} {k : Mor Y Z} (e : ShortExactA f k) :
    fullCost g Y = fullCost g X + fullCost g Z :=
  fullCost_add g (Eventually.of_forall fun i => price_ses g ((ShortExactA.pi_iff _ _).mp e i))

lemma fullCost_next (X : g.sky) {a : ℝ≥0∞}
    (h : Tendsto (fun i => ENNReal.ofReal (g.cost X i)) g.U.f (𝓝 a)) :
    fullCost g X = a + fullCost g ((raw g).app X).range.obj := by
  refine tendsto_nhds_unique (price_limit g X) ((h.add (price_limit g _)).congr ?_)
  intro i
  rw [price_next g i X, ENNReal.ofReal_add (g.nonneg _ _) (price_nonneg _ _ _)]

variable {g}

lemma AOut.next (h : AOut g (n+1) X) : AOut g n ((raw g).app X).range.obj := by
  filter_upwards [h] with i hi
  obtain ⟨e⟩ := range_comparison (Ac.eval_exact g.C i) ((raw g).app X)
  exact hi.next.sub e.hom_monic

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
