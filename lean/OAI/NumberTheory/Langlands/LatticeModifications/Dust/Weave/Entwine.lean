module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Full solutions are valid; on separated slots they factor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

namespace Weave

variable {N : Ac.{0}} [Tensor N]

section

variable {α : Type} [DecidableEq α]
variable {w : Weave N α} {F : Finset α} {c d e : Cell α} {X : N}

lemma Full.project (f : w.Full F) (fit : c.Fits F) {x : Mor X (w.cell c).col}
    (h : x ≫ₐ (w.cell c).d = 0) :
    x ≫ₐ w.retract c ≫ₐ w.inc c = x := by
  apply (tRUnit _).inv_isIso.cancel_right.mp
  calc
    _ = (x ≫ₐ (tRUnit _).inv) ≫ₐ w.retract c ▷ₐ _ ≫ₐ w.inc c ▷ₐ _ := by strings
    _ = _ := f.factor fit _ (by
      calc
        _ = (x ≫ₐ (w.cell c).d) ≫ₐ (tRUnit _).inv := by strings
        _ = 0 := by rw [h, Mor.zero_seq])

lemma Cycles.inc_left (f : w.Cycles F) (fit : c.Fits F)
    {Y} (g : Mor X Y) :
    w.inc c ⊗ₐ g ≫ₐ (w.cell c).d ▷ₐ _ = 0 := by
  calc
    _ = _ ◁ₐ g ≫ₐ (w.inc c ≫ₐ (w.cell c).d) ▷ₐ _ := by strings
    _ = 0 := by
      rw [f.complex fit]
      have h : (0 : Mor (w.v c) (w.cell c).row) ▷ₐ Y = 0 := (tRight Y).map_zero ..
      rw [h, Mor.seq_zero]

lemma Cycles.product (f : w.Cycles F) (j : Join c d e) (fit : e.Fits F) :
    (w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e) ≫ₐ (w.cell e).d = 0 := by
  rw [Mor.seq_assoc]
  apply f.toValid.zip_zero j fit (f.inc_left (j.leftCell fit) _)
  calc
    _ = (tBraid ..).hom ≫ₐ w.inc d ⊗ₐ w.inc c ≫ₐ (w.cell d).d ▷ₐ _ := by strings
    _ = 0 := by rw [f.inc_left (j.swapCells.leftCell fit), Mor.seq_zero]

lemma mult_zip (w : Weave N α) (c d e : Cell α) :
    w.mult c d e = (w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e) ≫ₐ w.retract e := by
  unfold mult
  congr 1
  apply bipro.ext_in
  intro s
  erw [bipro.lift_proj, Mor.seq_assoc, Mill.zip_proj,
    ← Mor.seq_assoc (w.inc c ⊗ₐ w.inc d), tMap_seq_tMap]
  rfl

theorem Full.valid (f : w.Full F) : w.Valid F where
  toCycles := f.toCycles
  plain {A} ha := by
    have fit : (Cell.mk A ∅).Fits F :=
      ⟨ha, Finset.empty_subset _, fun hi => (Finset.notMem_empty _ hi).elim⟩
    rw [← Mor.aid_seq (w.retract _ ≫ₐ _)]
    apply f.project fit
    apply bipro.ext_in
    intro p
    exact (Finset.notMem_empty _ p.mates.mem).elim
  compat {c d e} j fit s := by
    unfold coord
    erw [mult_zip, Mor.seq_assoc, ← Mor.seq_assoc (w.retract _),
      ← Mor.seq_assoc, f.project fit (f.product j fit), Mor.seq_assoc,
      Mill.zip_proj, ← Mor.seq_assoc, tMap_seq_tMap]
    rfl

end

namespace Full
variable {w : Weave N Badge} {F : Badges} {c d e : Cell Badge}
variable (f : w.Full F)

private lemma base (c : Cell Badge) : Badges.slots c.A ⊆ c.slots :=
  Finset.subset_union_left

private lemma shifted (sep : w.b.Separates F) (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots) (i : Badges) (ic : i ∈ c.G) :
    (w.b.mul (c.A ∪ i) d.A (e.A ∪ i)).IsIso := by
  have ie := j.dust.left ic
  have ei : CatWords e.A i (e.A ∪ i) := ⟨fit.apart ie, rfl⟩
  have ci : CatWords c.A i (c.A ∪ i) := ⟨(j.leftCell fit).apart ic, rfl⟩
  have cat : CatWords (c.A ∪ i) d.A (e.A ∪ i) :=
    deg_cat (by rw [← ei.add, ← ci.add, add_right_comm, j.base.add])
  apply sep cat (Finset.union_subset fit.sub (Finset.mem_powerset.mp (fit.grains ie)))
  refine apart.mono ?_ (base d)
  rw [Badges.slots, Finset.image_union]
  exact Finset.union_subset (base c)
    (fun _ h => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,ic,h⟩)))

include f

variable (sep : w.b.Separates F)
include sep

private lemma fixed_left (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots)
    {X} (x : Mor X ((w.cell c).col ⊗ₒ (w.cell d).col))
    (h : x ≫ₐ w.zip c d e ≫ₐ (w.cell e).d = 0) :
    x ≫ₐ (w.retract c ≫ₐ w.inc c) ▷ₐ _ = x := by
  rw [wr_seq]
  exact f.factor (j.leftCell fit) _
    (f.toValid.zip_cleaves j fit (shifted sep j fit apart) h)

private lemma fixed (j : Join c d e) (fit : e.Fits F)
    (apart : Disjoint c.slots d.slots)
    {X} (x : Mor X ((w.cell c).col ⊗ₒ (w.cell d).col))
    (h : x ≫ₐ w.zip c d e ≫ₐ (w.cell e).d = 0) :
    x ≫ₐ w.retract c ⊗ₐ w.retract d ≫ₐ w.inc c ⊗ₐ w.inc d = x := by
  rw [tMap_seq_tMap, ← wr_seq_wl, ← Mor.seq_assoc,
    fixed_left f sep j fit apart _ h]
  apply (tBraid ..).hom_isIso.cancel_right.mp
  calc
    _ = (x ≫ₐ (tBraid ..).hom) ≫ₐ (w.retract d ≫ₐ w.inc d) ▷ₐ _ := by strings
    _ = _ := fixed_left f sep j.swapCells fit apart.symm _ (by
      rw [Mor.seq_assoc, ← Mor.seq_assoc (tBraid ..).hom,
        ← f.toValid.zip_braid j fit, h])

omit [Tensor N] f sep in
private lemma restrict_iso {A B X Y : N}
    {i : Mor A X} {p : Mor X A} {k : Mor B Y} {q : Mor Y B}
    (z : IsoA X Y)
    (a : i ≫ₐ p = aid _) (b : k ≫ₐ q = aid _)
    (l : (i ≫ₐ z.hom) ≫ₐ q ≫ₐ k = i ≫ₐ z.hom)
    (r : (k ≫ₐ z.inv) ≫ₐ p ≫ₐ i = k ≫ₐ z.inv) :
    ((i ≫ₐ z.hom) ≫ₐ q).IsIso := by
  refine (IsoA.mk ((i ≫ₐ z.hom) ≫ₐ q) ((k ≫ₐ z.inv) ≫ₐ p) ?_ ?_).hom_isIso
  · calc
      _ = ((i ≫ₐ z.hom) ≫ₐ q ≫ₐ k) ≫ₐ z.inv ≫ₐ p := by simp
      _ = _ := by rw [l, Mor.seq_assoc, z.hom_inv_seq, a]
  · calc
      _ = ((k ≫ₐ z.inv) ≫ₐ p ≫ₐ i) ≫ₐ z.hom ≫ₐ q := by simp
      _ = _ := by rw [r, Mor.seq_assoc, z.inv_hom_seq, b]

theorem separates : w.Separates F := by
  intro c d e j fit apart
  have zipped : (w.zip c d e).IsIso := Mill.zip_iso j
    (f.toValid.prod_iso (sep j.base fit.sub (apart.mono (base c) (base d))) j.dust fit.grains)
  rw [mult_zip]
  refine restrict_iso (i := w.inc c ⊗ₐ w.inc d) (p := w.retract c ⊗ₐ w.retract d)
    zipped.iso ?_ (f.split fit) (f.project fit (f.product j fit)) ?_
  · rw [tMap_seq_tMap, f.split (j.leftCell fit), f.split (j.swapCells.leftCell fit)]
    strings
  · apply fixed f sep j fit apart
    change _ ≫ₐ zipped.iso.hom ≫ₐ _ = _
    rw [Mor.seq_assoc, zipped.iso.inv_hom_seq, f.complex fit]

end Full

end Weave

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
