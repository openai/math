module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Amplifying even the local label markings

Here are the additional details for Paper 2 L161–164 on retaining the finite
Galois labels with local rules. Use with a tape carrying the assembled labels + their
cargo, and a neutral bundle of rank one. The bundle for amplification is on the left
(opposite wording to L161–162) as in `Tape.amplify`. The proof exploits exactness of
tensoring, degree preservation and the natural map comparing windows after tensoring
to tensors of windows. In particular the local cell transports since it is the kernel
of the reduced slot quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product
open scoped Ac
open ArithmeticIntersections Arith Boarding

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {F : GField}
variable (A : R.Bundle)

def amplifiedPort {T : ℝ → R.Bundle} (X : Port T) :
    Port (fun w => A.tensor (T w)) where
  X w := A.tensor (X.X w)
  ev w := A.obj ◁ₐ X.ev w
  rad p u w := A.obj ◁ₐ X.rad p u w

def amplifiedCargo (c : Cargo t F) : Cargo (t.amplify A) F where
  port B s := amplifiedPort A (c.port B s)
  deliver B s w := A.obj ◁ₐ c.deliver B s w

section

variable (ν : R.Place) (a b : ℝ)

private def cmp (X : R.C) :
    IsoA (A.tensorLeft.c (ν.reduce a b X)) (ν.reduce a b (A.tensorLeft.c X)) :=
  (tAssoc ..).symm

private theorem carries {X Y : R.C} (f : Mor X Y) :
    A.tensorLeft.c.Carries (cmp A ν a b X) (cmp A ν a b Y)
      ((ν.reduce a b).map f) ((ν.reduce a b).map (A.tensorLeft.c.map f)) :=
  tAssoc_inv_nat _ f _

variable {ν a b} {T : ℝ → R.Bundle} {X Y : Port T}

private theorem clear {q} (h : X.Clear ν q) : (amplifiedPort A X).Clear ν q where
  broad {a b} hab := (h.broad hab).mono fun w hw => by
    change ((ν.reduce a b).map (A.tensorLeft.c.map (X.ev w))).Epic
    rw [(carries ..).eq]
    exact (IsoA.inv_epic _).seq ((A.tensorLeft.exactC.map_epic hw).seq (IsoA.hom_epic _))
  away {a b u w} hab huw := by
    change ((ν.reduce a b).map (A.tensorLeft.c.map (X.rad q u w))).IsIso
    rw [(carries ..).eq]
    exact (IsoA.inv_isIso _).seq
      ((AF.map_isIso _ (h.away hab huw)).seq (IsoA.hom_isIso _))

theorem amplify_crosses {f} (h : X.Crosses Y ν a b f) :
    (amplifiedPort A X).Crosses (amplifiedPort A Y) ν a b
      (fun w => (tAssoc ..).hom ≫ₐ A.obj ◁ₐ f w ≫ₐ (tAssoc ..).inv) := by
  have hf := fun w => A.tensorLeft.c.carries (cmp A ν a b (X.X w).obj)
    (cmp A ν a b (Y.X w).obj) (f w)
  constructor
  · intro w hw
    exact ((carries A ν a b (X.ev w)).seq (hf w)).of_eq
      (carries A ν a b (Y.ev w)) (h.ev hw)
  · intro p u w huw
    exact ((carries A ν a b (X.rad p u w)).seq (hf w)).of_eq
      ((hf u).seq (carries A ν a b (Y.rad p u w))) (h.rad p huw)

end

open Cargo

variable {l : t.Label F.G} {l' : (t.amplify A).Label F.G} {c : Cargo t F}

private theorem clustered (hc : (amplifiedCargo A c).Good l')
    {K : Palette R F} {v : FinPlace F} [(K.spec v).Good]
    (h : c.Clustered l K v) :
    (amplifiedCargo A c).Clustered l' K v := by
  have kernel (a b B w s) :
      ((K.reduce v a b).map ((amplifiedCargo A c).deliver B s w)).ker =
        localCell l' K v a b B w sᶜ := by
    unfold localCell
    rw [← hc.ker]
    exact ((K.spec v).sp_ker_of_epic a b _ _ _ (hc.epic B s w)).symm
  have ex := A.tensorLeft.exactC
  have move (a b B w s) :
      localCell l' K v a b B w s =
        A.tensorLeft.c.subVia (cmp A (K.place v) a b (t.S B w).obj)
          (localCell l K v a b B w s) := by
    rw [← compl_compl s, ← kernel, ← h.ker]
    exact ((carries A (K.place v) a b (c.deliver B sᶜ w)).subVia_ker ex).symm
  constructor
  · intro B q hq
    exact clear A (h.slot_clear B hq)
  · intro B s q hq
    exact clear A (h.clear B s hq)
  · exact kernel
  · intro a b hab B w s hs
    obtain ⟨h₁, h₂⟩ := h.compl hab B w hs
    constructor
    · rw [move, move, disjoint_iff, ← ex.subVia_inf, h₁.eq_bot, AF.subVia_bot]
    · rw [move, move, codisjoint_iff, ← ex.subVia_sup, h₂.eq_top, AF.subVia_top]
  · intro a b hab B w s r hs
    rw [move, move, move, h.union hab B w hs, ex.subVia_sup]
  · intro a b hab B w s r hs
    rw [move, move, move, h.inter hab B w hs, ex.subVia_inf]
  · intro j B C s s' a b hab hc
    obtain ⟨f, hf⟩ := h.crosses hab hc
    exact ⟨_, amplify_crosses A hf⟩

/-- The **old** finite Galois markings survive amplifying the tape (no identification with
the new markings at finite quotients is needed). Given the label on the amplified tape
with the evident formula for cells, we transport their pricing and their local
quotient-slot calculus (also at ramified places). The cluster crosses transport by
tensoring as well (see `amplify_crosses`). -/
theorem amplify_cargo (hn : A.Neutral) (hr : A.rank = 1)
    (cell : ∀ B w s, l'.cell B w s = (tLeft A.gen).sub (l.cell B w s))
    (hl : l.Priced F) (hc : c.Good l) :
    l'.Priced F ∧ (amplifiedCargo A c).Good l' ∧
    ∀ (K : Palette R F) v, (K.spec v).Good → c.Clustered l K v →
      (amplifiedCargo A c).Clustered l' K v := by
  have h : A.tensorLeft.Dilates 1 := hr ▸ A.dilates_tensorLeft hn (by rw [hr]; norm_num)
  have rank (X) : (A.tensor X).rank = X.rank :=
    (h.cmp_rank X (A.tensor X) (.refl _)).trans (one_mul _)
  have deg (X) : (A.tensor X).deg = X.deg :=
    (h.cmp_deg X (A.tensor X) (.refl _)).trans (one_mul _)
  have mult : (t.amplify A).mult = t.mult := by
    change A.rank * t.mult = _
    rw [hr, one_mul]
  have move (B w s) : l'.cell B w s = A.tensorLeft.subCmp (t.S B w)
      ((t.amplify A).S B w) (.refl _) (l.cell B w s) := by
    change _ = A.tensorLeft.subCmp (t.S B w) (A.tensor (t.S B w)) (.refl _) (l.cell B w s)
    rw [cell, AddMap.subCmp, Bundle.cmp_tensorLeft, AF.subVia_refl]
    rfl
  have d (B w s) :
      ((t.amplify A).S B w).d (l'.cell B w s) = (t.S B w).d (l.cell B w s) := by
    rewrite [move]
    have e := h.d_subCmp (t.S B w) ((t.amplify A).S B w)
      (.refl _) (X := l.cell B w s) (hl.rational B w s)
    rw [EReal.coe_one, one_mul] at e
    exact e
  constructor
  · constructor
    · intro B w s
      rewrite [move]
      exact AddMap.rational_subCmp (m := A.tensorLeft) (t.S B w) ((t.amplify A).S B w)
        (.refl _) (X := l.cell B w s) (hl.rational B w s)
    · intro B w s
      rw [d, mult]
      change (A.tensor (t.S B w)).deg - _ ≤ _
      rw [deg]; exact hl.price ..
  suffices cg : (amplifiedCargo A c).Good l' from ⟨cg, fun _ _ _ => clustered A cg⟩
  constructor
  · intro B s w
    exact A.tensorLeft.exactC.map_epic (hc.epic B s w)
  · intro B s w
    rw [cell, ← hc.ker]
    let X := t.S B w
    let Y := (c.port B s).X w
    change ((A.tensor X).map (A.tensor Y) (A.obj ◁ₐ c.deliver B s w)).ker = _
    rewrite [Bundle.map_tensor, Bundle.map_aid]
    exact (A.tensorLeft.exactG.sub_ker (X.map Y (c.deliver B s w))).symm
  · intro B s w
    exact (A.tensorLeft.c.map_seq (t.ev B w) (c.deliver B s w)).symm.trans
      (congrArg A.tensorLeft.c.map (hc.ev B s w))
  · intro p B s u w huw
    exact (A.tensorLeft.c.map_seq (t.radS p B u w) (c.deliver B s w)).symm.trans
      ((congrArg A.tensorLeft.c.map (hc.rad p B s huw)).trans (A.tensorLeft.c.map_seq ..))
  · intro B s w
    change (A.tensor ((c.port B s).X w)).rank = (A.tensor (t.S B w)).rank * _
    rw [rank, rank, hc.rank]
  · intro B s w
    rw [mult]
    exact (deg ((c.port B s).X w)).trans_le (hc.price B s w)
  · intro B s w
    rw [d, mult]; exact hc.cell_price ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
