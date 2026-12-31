module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Frame laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac
open Filter

open Dust Supply

variable {K N C : Ac.{0}} [Tensor K] {E : Costumer K}
  [Tensor N] {G : TFun K N} [Abel C]
  {T : Tray} (ζ : E.Glaze)
  (d : Chart (E.mill T) G) (F : AF N C)

/-- A chromed chart: split, with ordinary pages and signed columns
holding places in fixed flags on global wires. -/
structure Chrome : Prop where
  valid : d.Valid T.badges
  positive {A} : A ⊆ T.badges →
    ∃ (X : K) (f : Mor X ((E.mill T).b.v A)),
      (ζ.pages T A).mem f ∧ (F.map (d.base A).up).range = (F.map (G.map f)).range
  negative {c : Cell Badge} : c.Fits T.badges →
    ∃ (X : K) (f : Mor (((E.mill T).cell c).col) X),
      (ζ.columns T c).mem f ∧
      (F.map (d.weave.retract c)).ker = (F.map ((d.col c).up ≫ₐ G.map f)).ker

variable {ζ d F}

omit [Tensor N] in
private lemma cut {X Y Z W : N} {u : Mor X Y} {v : Mor Y X} {f : Mor X Z} {g : Mor X W}
    (s : v ≫ₐ u = aid _)
    (h : (F.map ((u ≫ₐ v) ≫ₐ f)).ker = (F.map ((u ≫ₐ v) ≫ₐ g)).ker) :
    (F.map (v ≫ₐ f)).ker = (F.map (v ≫ₐ g)).ker := by
  have k := congrArg (F.map v).pull h
  simpa only [← Mor.ker_seq, ← AF.map_seq, Mor.seq_assoc, raₐ% s] using k

lemma chrome {S} {x : Costume E S} (h : x.Shiny ζ) {a : S.Record} (s : a.Sound) (v : x.View) :
    Chrome ζ (x.chart a) (x.eye v).eval where
  valid := h.valid a s
  positive {A} ha := by
    obtain ⟨X, f, hf, hg⟩ := h.positive a A s ha
    exact ⟨X, f, hf, hg v⟩
  negative {c} hc := by
    obtain ⟨X, f, hf, hg⟩ := h.negative a c s hc
    exact ⟨X, f, hf, cut ((h.valid a s).quotient.col hc.sub) (hg v)⟩

private lemma trim {X Y : C} {u : Mor X Y} {v : Mor Y X} (s : u ≫ₐ v = aid _) :
    (aid _ - v ≫ₐ u).ker = u.range := by
  apply le_antisymm
  · let p := (aid _ - v ≫ₐ u).ker
    have h : p.incl ≫ₐ (aid _ - v ≫ₐ u) = 0 := Mor.le_ker_iff.mp le_rfl
    rw [Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc, sub_eq_zero] at h
    change p ≤ u.range
    rw [← Sb.range_incl p, h]
    exact Mor.range_seq_le ..
  · rw [Mor.range_le_ker_iff, Mor.seq_sub, Mor.seq_aid, raₐ% s, sub_self]

lemma Chrome.range_inc (h : Chrome ζ d F) {c : Cell Badge} (hc : c.Fits T.badges) :
    (F.map (d.weave.inc c)).range =
      (F.map (d.col c).down).push (F.map (d.cob c)).ker := by
  have hd : (F.map (d.col c).down).Epic := by
    apply Mor.Epic.of_seq (f := F.map (d.col c).up)
    rw [← AF.map_seq, h.valid.quotient.col hc.sub, AF.map_aid]
    exact (Mor.IsIso.aid _).epic
  rw [Chart.cob, AF.map_seq, Mor.ker_seq, hd.push_pull]
  erw [AF.map_sub, F.map_seq (d.weave.retract c), AF.map_aid]
  exact (trim (by erw [← AF.map_seq, h.valid.signed.split hc, AF.map_aid])).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
