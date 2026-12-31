module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import OAI.NumberTheory.Langlands.FlagChain
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Sheets

An A-side carrier for alignment (Mirror, Spindle). It is a direct
sum over the entries of a roster of matched sectors, identified as a subobject
of a Stage room. The sheet remembers the room and how to embed; B-section
geometry will be added *on the sheet itself*.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var
open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable (S : Stage M N C)

/-- A copy of a carrier. -/
structure Sheet (X : C) where
  w : Ctx Noise
  E : N
  ι : Type
  [fin : Fintype ι]
  r : Roster w E ι
  inc : Mor X (S.room w E)

namespace Sheet

attribute [instance] fin

variable {S} {X Y : C} (s : Sheet S X)

abbrev slot := s.w.pos

def sector (i : s.ι) : Sb X := s.inc.pull (S.sector s.r i)

structure Valid : Prop where
  inhabited : Nonempty s.w.pos
  split : s.r.Split
  monic : s.inc.Monic
  range : s.inc.range = S.carrier s.r

def reg (x : Sb X) := S.Regular s.w s.E (s.inc.push x)
def g (x : Sb X) := S.g s.w s.E (s.inc.push x)
def mean (i : s.ι) := (s.r.mat i).mean M

abbrev euler [Measured C] := S.euler s.r

def tensor (t : Sheet S Y) : Sheet S (X ⊗ₒ Y) where
  w := s.w.pair t.w
  E := s.E ⊗ₒ t.E
  ι := s.ι × t.ι
  r := s.r.tensor t.r
  inc := (s.inc ⊗ₐ t.inc) ≫ₐ (S.join ..).hom

def amp (F : N) : Sheet S (X ⊗ₒ S.amp F) where
  w := s.w
  E := s.E ⊗ₒ F
  ι := s.ι
  r := s.r.amp F
  inc := s.inc ▷ₐ S.amp F ≫ₐ (tAssoc ..).hom ≫ₐ _ ◁ₐ (S.amp.mul ..).hom

-- Change identification of X, e.g. for passage to Clear.
def pull (e : IsoA Y X) : Sheet S Y where
  w := s.w
  E := s.E
  ι := s.ι
  r := s.r
  inc := e.hom ≫ₐ s.inc

variable {s : Sheet S X}

lemma Valid.push_sector (hs : s.Valid) (i : s.ι) :
    s.inc.push (s.sector i) = S.sector s.r i := by
  rw [sector, Mor.push_pull, hs.range, Stage.carrier]
  exact inf_eq_left.mpr <| Finset.le_sup (Finset.mem_univ i)

lemma Valid.top (hs : s.Valid) : Finset.univ.sup s.sector = ⊤ := by
  rw [← top_le_iff, ← hs.monic.push_le_push, Mor.push_top, hs.range, Stage.carrier]
  apply Finset.sup_le
  intro i hi
  rw [← hs.push_sector]
  exact s.inc.push_mono (Finset.le_sup hi)

/-- Grade by sectors in specified order. -/
def Valid.greedy {n} (hs : s.Valid) (e : Fin n ≃ s.ι) : FlagChain (Sb X) n where
  cut k := (Finset.univ.filter fun i => (e.symm i).val < k.val).sup s.sector
  mono _ _ h := Finset.sup_mono <| by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun k => k.trans_le h
  cut_zero := by simp
  cut_last := by simp [hs.top]

lemma Valid.greedy_hi {n} (hs : s.Valid) (e : Fin n ≃ s.ι) (i : Fin n) :
    (hs.greedy e).hi i = s.sector (e i) ⊔ (hs.greedy e).lo i := by
  classical
  simp only [FlagChain.hi, FlagChain.lo, Valid.greedy, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sup_insert]
  congr 1
  ext j
  obtain ⟨j, rfl⟩ := e.surjective j
  simp [le_iff_eq_or_lt, Fin.ext_iff]

lemma Valid.pull (hs : s.Valid) (e : IsoA Y X) : (s.pull e).Valid where
  inhabited := hs.inhabited
  split := hs.split
  monic := e.hom_monic.seq hs.monic
  range := by
    change (e.hom ≫ₐ s.inc).range = S.carrier s.r
    rw [Mor.range_seq, e.hom_epic.range, Mor.push_top, hs.range]

end Sheet

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
