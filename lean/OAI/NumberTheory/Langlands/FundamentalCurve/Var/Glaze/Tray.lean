module

public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Raw
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Trays

Transfer of cuts and morphisms from inner-neutral families to
the flattened raw limit. Strict tensor behavior.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Glaze
open scoped Ac
open ArithmeticIntersections Spindle Filter Topology

variable {I J : Type} [Serre.Available.{0}]
variable (V : UFrame J) (U : UFrame I) (R : Arith) [R.NeutralTensor]

abbrev last := V.bind (fun _ => U)
abbrev board := V.ranked (fun _ => Clear U R)
abbrev double := (board V U R).cat
abbrev press : TFun (double V U R) (Clear (last V U) R) :=
  V.rankedFlatT (fun _ => U) (fun _ _ => R.N)
abbrev kiln : TFun (double V U R) (Raw (last V U) R) :=
  (press V U R).seq (amber _ _)

variable {V U R}

local notation "P" => board V U R
local notation "F" => kiln V U R
variable {X Y Z : double V U R} {A B C : Raw (last V U) R}

lemma kiln_mul (X Y : double V U R) : (F).mul X Y = IsoA.refl _ := by
  apply IsoA.IsRefl.unique _ (IsoA.isRefl_refl _)
  exact (show ((amber _ _).mul _ _).IsRefl by rw [amber_mul]; exact IsoA.isRefl_refl _).trans
    ((IsoA.isRefl_refl _).iso _)

lemma kiln_unit : (F).unit = IsoA.refl _ := by
  apply IsoA.IsRefl.unique _ (IsoA.isRefl_refl _)
  exact (show (amber _ _).unit.IsRefl by rw [amber_unit]; exact IsoA.isRefl_refl _).trans
    ((IsoA.isRefl_refl _).iso _)

lemma kiln_scales : (F).toAF.Scales 1 :=
  (UFrame.rankedFlat_scales ..).seq_one
    (AF.scales_one_iff.mpr ⟨amber_exact .., amber_len _ _⟩)

/-- A raw wire matching double representatives. -/
def Tray (X : double V U R) (A : Raw (last V U) R) : Prop := F X = A

namespace Tray

lemma unit : Tray (tUnit (double V U R)) (tUnit _) := rfl

lemma tensor (h : Tray X A) (k : Tray Y B) : Tray (X ⊗ₒ Y) (A ⊗ₒ B) := by cases h; cases k; rfl

def paint (h : Tray X A) (s : ∀ j, Sb (X.rep j)) : Sb A := by
  cases h
  exact (F).toAF.sub ((P).sub X s)

def thread (h : Tray X A) (k : Tray Y B) (f : ∀ j, Mor (X.rep j) (Y.rep j)) : Mor A B := by
  cases h; cases k
  exact (F).map ((P).map X Y f)

variable (h : Tray X A) (k : Tray Y B) (l : Tray Z C)

lemma congr {s t : ∀ j, Sb (X.rep j)} (e : ∀ᶠ j in V.f, s j = t j) :
    h.paint s = h.paint t := by
  cases h
  exact congrArg (F).toAF.sub ((P).sub_congr_ae X e)

lemma bot : h.paint (fun _ => ⊥) = ⊥ := by
  cases h
  change (F).toAF.sub _ = _
  rw [(P).sub_bot, AF.sub_bot]

lemma top : h.paint (fun _ => ⊤) = ⊤ := by
  cases h
  change (F).toAF.sub _ = _
  rw [(P).sub_top, AF.sub_top]

lemma inf (s t) : h.paint (fun j => s j ⊓ t j) = h.paint s ⊓ h.paint t := by
  cases h
  exact (congrArg (F).toAF.sub ((P).sub_inf X s t)).trans (kiln_scales.exact.sub_inf _ _)

lemma sup (s t) : h.paint (fun j => s j ⊔ t j) = h.paint s ⊔ h.paint t := by
  cases h
  exact (congrArg (F).toAF.sub ((P).sub_sup X s t)).trans (kiln_scales.exact.sub_sup _ _)

lemma push (f s) : k.paint (fun j => (f j).push (s j)) = (h.thread k f).push (h.paint s) := by
  cases h; cases k
  exact (congrArg (F).toAF.sub ((P).sub_push X Y f s)).trans (kiln_scales.exact.sub_push _ _)

lemma pull (f s) : h.paint (fun j => (f j).pull (s j)) = (h.thread k f).pull (k.paint s) := by
  cases h; cases k
  exact (congrArg (F).toAF.sub ((P).sub_pull X Y f s)).trans (kiln_scales.exact.sub_pull _ _)

lemma paint_tensor (s t) :
    (h.tensor k).paint (fun j => (s j).tensor (t j)) = (h.paint s).tensor (k.paint t) := by
  cases h; cases k
  refine (congrArg (F).toAF.sub ((P).sub_tensor X Y s t)).trans ?_
  rw [(F).toSTFun.sub_tensor kiln_scales.exact.rightExact, kiln_mul, IsoA.refl_hom, Mor.aid_push]
  rfl

lemma tendsto_paint (s) : Tendsto (fun j => (len _).sb (s j)) V.f (𝓝 ((len _).sb (h.paint s))) := by
  cases h
  change Tendsto _ _ (𝓝 ((len _).sb ((F).toAF.sub _)))
  rw [kiln_scales.sb_eq]
  exact (V.ranked_transfers _).sb ..

lemma aid_eq : h.thread h (fun _ => aid _) = aid _ := by
  cases h
  change (F).map ((P).map _ _ _) = _
  rw [ULPlan.map_aid, AF.map_aid]

lemma seq (f g) :
    h.thread l (fun j => f j ≫ₐ g j) = h.thread k f ≫ₐ k.thread l g := by
  cases h; cases k; cases l
  exact (congrArg (F).map ((P).map_seq X Y Z f g)).trans ((F).toAF.map_seq ..)

lemma map_tensor {X' Y' A' B'} (h' : Tray X' A') (k' : Tray Y' B') (f g) :
    (h.tensor k).thread (h'.tensor k') (fun j => f j ⊗ₐ g j) =
      h.thread h' f ⊗ₐ k.thread k' g := by
  cases h; cases k; cases h'; cases k'
  refine (congrArg (F).map ((P).map_tensor X X' Y Y' f g)).trans ?_
  simpa only [kiln_mul, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid] using!
    ((F).mul_nat ((P).map X X' f) ((P).map Y Y' g)).symm

lemma map_inv (f : ∀ j, IsoA (X.rep j) (Y.rep j)) (e : IsoA A B)
    (he : h.thread k (fun j => (f j).hom) = e.hom) :
    k.thread h (fun j => (f j).inv) = e.inv := by
  apply e.hom_epic.cancel.mp
  rw [e.hom_inv, ← he, ← seq]
  simpa using h.aid_eq

lemma map_assoc :
    ((h.tensor k).tensor l).thread (h.tensor (k.tensor l))
      (fun _ => (tAssoc ..).hom) = (tAssoc ..).hom := by
  cases h; cases k; cases l
  refine (congrArg (F).map ((P).map_tAssoc_hom X Y Z)).trans ?_
  simpa only [kiln_mul, IsoA.refl_hom, tMap_aid, Mor.aid_seq, Mor.seq_aid] using!
    (F).assoc X Y Z

lemma map_braid :
    (h.tensor k).thread (k.tensor h)
      (fun _ => (tBraid ..).hom) = (tBraid ..).hom := by
  cases h; cases k
  refine (congrArg (F).map ((P).map_tBraid_hom X Y)).trans ?_
  simpa only [kiln_mul, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid] using!
    (F).braid X Y

lemma map_lunit :
    (unit.tensor h).thread h
      (fun _ => (tLUnit ..).hom) = (tLUnit ..).hom := by
  cases h
  refine (congrArg (F).map ((P).map_tLUnit_hom X)).trans ?_
  simpa only [kiln_mul, kiln_unit, IsoA.refl_hom, tMap_aid, Mor.aid_seq] using!
    (F).lunit X

lemma map_runit :
    (h.tensor unit).thread h
      (fun _ => (tRUnit ..).hom) = (tRUnit ..).hom := by
  cases h
  refine (congrArg (F).map ((P).map_tRUnit_hom X)).trans ?_
  simpa only [kiln_mul, kiln_unit, IsoA.refl_hom, tMap_aid, Mor.aid_seq] using!
    (F).runit X

end Tray
end Glaze
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
