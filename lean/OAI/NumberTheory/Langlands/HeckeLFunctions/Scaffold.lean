module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Shield
public import OAI.NumberTheory.Langlands.JetCriterion
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.CutbackProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Cutback.ForkProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Valid.VenueProof
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Venue infrastructure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Shadow
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {k : Type} [Field k]

namespace Scope

private lemma frobenius {D : Ac.{0}} [Abel D] (l : Length D ℝ)
    {X Y Z W : D} (f : Mor X Y) (g : Mor Y Z) (h : Mor Z W) :
    l.rk (f ≫ₐ g) + l.rk (g ≫ₐ h) ≤ l.rk g + l.rk (f ≫ₐ g ≫ₐ h) := by
  have := l.sb_mono (inf_le_inf_right h.ker (f.range_seq_le g))
  rw [← Mor.seq_assoc]
  linarith [l.rk_seq_add (f ≫ₐ g) h, l.rk_seq_add g h]

theorem Dress.sylvester {G : Ground} {A : Arena G} (d : S.Dress A k) :
    d.W.Sylvester where
  sylvester f g h := by
    unfold Dress.W
    erw [d.rank_eq, d.rank_eq, d.rank_eq, d.rank_eq]
    exact frobenius (len S.D) (S.val f) (S.val g) (S.val h)

theorem Desk.Fits.kerSplit {D : S.Desk k} {b : S.Beam}
    (h : D.Fits b) [S.sys.HasTransverse] : (D.W b).KerSplit := by
  have := h.laws
  refine (Dress.cutback _ ?_).kerSplit
  exact fun p => (b.clear_iff.mpr (h.valid.map p)).rat

end Scope

namespace Studio.Venue.Valid

variable {U : Studio T k} {n : ℕ} {V : U.Venue S n}
  (u : U.Valid) (v : V.Valid) [S.sys.HasTransverse]
include u

theorem scaffold {a : v.hall.Action} (l : a.Law) (hs : V.Shield) :
    Axes.Scaffold (v.colors a) where
  law := l.law
  colors := v.colors_valid u l
  stable := v.hall.stable
  kerSplit := v.family.all.kerSplit
  sylvester := by
    have := v.hall.d.sylvester
    exact (v.hall_valid u).good.sylvester
  heats := v.heats
  separates := v.separates u l hs
  face := l.face

end Studio.Venue.Valid

end OAI.NumberTheory.Langlands.HeckeLFunctions
