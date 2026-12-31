module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Stripe
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col.Column
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Sheets on columns

Exits are column extensions (`Hull.encol`). Striped cuts are the
Hull assembler. The column input and output coordinate maps preserve
the incidence diagrams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Spindle
namespace Sheet

open CategoryTheory.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}
variable (s : Sheet S X) (c : Col)

omit [Tensor N] [Abel C] [Tensor C] in
private theorem inc_af (F : AF N C) (B : N) (j) :
    (c.pack (F B)).inc j ≫ₐ (c.af F B).hom =
      F.map ((c.pack B).inc j) := by
  have h := Pack.inc_map (c.pack (F B)) ((c.pack B).af F) (aid _) j
  rw [Mor.aid_seq] at h
  exact h

omit [Tensor N] [Abel C] [Tensor C] in
private theorem af_proj (F : AF N C) (B : N) (j) :
    (c.af F B).hom ≫ₐ F.map ((c.pack B).proj j) =
      (c.pack (F B)).proj j := by
  have h := Pack.map_proj (c.pack (F B)) ((c.pack B).af F) (aid _) j
  rw [Mor.seq_aid] at h
  exact h

/-- Incidence square for column feed. -/
theorem feed_inc (j) :
    (c.pack X).inc j ≫ₐ (s.col c).inc =
      s.inc ≫ₐ S.move s.w ((c.pack s.E).inc j) := by
  dsimp only [col]
  erw [← Mor.seq_assoc, Col.feed_map, Mor.seq_assoc, inc_af c (S.table s.w) s.E]
  rfl

/-- Incidence square for column draw. -/
theorem inc_draw (j) :
    (s.col c).inc ≫ₐ S.move s.w ((c.pack s.E).proj j) =
      (c.pack X).proj j ≫ₐ s.inc := by
  change _ ≫ₐ (S.table s.w).map _ = _
  dsimp only [col]
  erw [Mor.seq_assoc, af_proj, Col.map_draw]
  rfl

private theorem feed_hem (i : s.ι) (j) :
    s.hem i ≫ₐ S.move s.w ((c.pack s.E).inc j) =
      (s.stripe i).map ((c.pack (s.r.p i)).inc j) ≫ₐ (s.col c).hem i := by
  change ((s.warp i).incl ⊗ₐ S.amp.map (s.r.enter i)) ≫ₐ _ ◁ₐ S.amp.map _ =
    _ ◁ₐ S.amp.map ((c.pack (s.r.p i)).inc j) ≫ₐ
      ((s.warp i).incl ⊗ₐ S.amp.map (c.map (s.r.enter i)))
  erw [tMap_seq_tMap, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq,
    ← AF.map_seq, ← AF.map_seq, Col.feed_map]

variable [TensorExact C] {s}
namespace Valid

private theorem col_hem (hs : s.Valid) (i : s.ι) :
    c.map (hs.exit i) ≫ₐ (s.col c).inc =
      (c.af (s.stripe i) _).hom ≫ₐ (s.col c).hem i := by
  apply (c.pack (s.stripe i _)).ext_out
  intro j
  erw [← Mor.seq_assoc, Col.feed_map, Mor.seq_assoc, feed_inc,
    ← Mor.seq_assoc (hs.exit i), exit_inc]
  erw [feed_hem, ← Mor.seq_assoc ((c.pack _).inc j), inc_af]

theorem col (hs : s.Valid) : (s.col c).Valid where
  inhabited := hs.inhabited
  split := by
    obtain ⟨π,on,off⟩ := hs.split
    refine ⟨fun i => c.map (π i), ?_, ?_⟩
    · intro i
      change c.functor.map (s.r.enter i) ≫ₐ c.functor.map (π i) = _
      erw [← AF.map_seq, on, AF.map_aid]
      rfl
    · intro i j h
      change c.functor.map (s.r.enter i) ≫ₐ c.functor.map (π j) = _
      erw [← AF.map_seq, off h, AF.map_zero]
      rfl
  monic := (c.functor_exact.map_monic hs.monic).seq (c.af (S.table s.w) _).hom_monic
  range := by
    apply covered (fun i => c.map (hs.exit i)) _ (hs.col_hem c)
    have e : c.functor.sub (Finset.univ.sup fun i => (hs.exit i).range) =
        Finset.univ.sup (fun i => c.functor.sub (hs.exit i).range) :=
      Finset.apply_sup_eq_sup_comp c.functor.sub
        (c.functor_exact.sub_sup) c.functor.sub_bot
    simp only [hs.sup_range, AF.sub_top, c.functor_exact.sub_range] at e
    exact e.symm

theorem exitCol (hs : s.Valid) (i : s.ι) :
    c.map (hs.exit i) =
      (c.af (s.stripe i) _).hom ≫ₐ (hs.col c).exit i := by
  apply (hs.col c).monic.cancel.mp
  erw [Mor.seq_assoc, exit_inc]
  exact hs.col_hem ..

theorem sectorCol (hs : s.Valid) (i : s.ι) :
    (s.col c).sector i = c.repeatCut (s.sector i) := by
  erw [← (hs.col c).range_exit, ← hs.range_exit, Col.repeatCut,
    c.functor_exact.sub_range]
  change _ = (c.map _).range
  erw [hs.exitCol, Mor.range_seq, Mor.Epic.range (IsoA.hom_epic _), Mor.push_top]
  rfl

theorem encol (hs : s.Valid) (i : s.ι) :
    Hull.encol (s.stripe i) (hs.exit i) c = (hs.col c).exit i := by
  apply (c.af (s.stripe i) (s.r.p i)).hom_epic.cancel.mp
  rw [← hs.exitCol]
  change (c.pack _).map _ (aid _) ≫ₐ Pack.map _ _ _ = (c.pack _).map _ _
  rw [Pack.map_seq, Mor.aid_seq]

theorem semble [Abel N] (hs : s.Valid) (u : ∀ i, Sb (c.eval (s.r.p i))) :
    Hull.semble s.stripe hs.exit c u = (hs.col c).striped u := by
  simp only [Hull.semble, hs.encol]
  rfl
