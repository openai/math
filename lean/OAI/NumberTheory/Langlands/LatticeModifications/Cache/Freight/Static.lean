module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural

/-! Bounded slot data; static/dynamic Tape preserves meal iso. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine

abbrev Trim (U : UFrame I) (p : Batch M.N) := Funded U (M.value p)

structure Port (U : UFrame I) (A : Finset ℕ) (p : Batch M.N) : Prop where
  stays : p.Stays U A
  trim : Trim U p

variable {U : UFrame I} {L : Lamps M} {A B : Finset ℕ} {p q p' q' : Batch M.N}

theorem Trim.ok (b : Bright L) (h : Trim U p) : (plank U L).ok (glow L p) := h.spare b

theorem trim (b : Bright L) (h : (plank U L).ok (glow L p)) : Trim U p := Spare.funded b h

abbrev duo (p q : Batch M.N) : Telex (tensor (M.value p) (M.value q)) (M.value (p.mul q)) :=
  fun i => (M.bench i).F.map (M.mult i _ _)

structure Harbor (U : UFrame I) (M : Machine I) (A B : Finset ℕ) : Prop where
  solo : M.SoloSlot U
  sep : Disjoint A B

theorem Harbor.symm (h : Harbor U M A B) : Harbor U M B A := ⟨h.solo, h.sep.symm⟩

namespace Harbor
variable (h : Harbor U M A B) (a : Port U A p) (b : Port U B q)
include h a b

theorem duo_wired : Wired U (duo p q) := by
  filter_upwards [h.solo, a.stays, b.stays] with i k l m
  exact (M.bench i).F.map_isIso (M.mult_isIso i k h.sep l m)

theorem mul_trim : Trim U (p.mul q) :=
  (h.duo_wired a b).funded.mp (a.trim.tensor b.trim)

theorem joint_trim (d : Bool) : Trim U (joint d p q) :=
  match d with
  | false => h.mul_trim a b
  | true => h.symm.mul_trim b a

variable [Serre.Available.{0}] (l : Bright L)
include l

theorem wr_iso (a' : Port U A p') {f : Tape M p p'} (hf : (mealMap U L f).IsIso) :
    (mealMap U L (f.wr q)).IsIso :=
  (paid_square l (f := twr f.fire _) (g := (f.wr q).fire)
    (h.duo_wired a b) (h.duo_wired a' b)
    (a.trim.tensor b.trim) (a'.trim.tensor b.trim)
    (Eventually.of_forall fun i => M.mult_wr i (f.val i) _)).mp
    (Paid.wr l a.trim a'.trim b.trim hf)

theorem wl_iso (b' : Port U B q') {g : Tape M q q'} (hg : (mealMap U L g).IsIso) :
    (mealMap U L (g.wl p)).IsIso :=
  (paid_square l (f := twl _ g.fire) (g := (g.wl p).fire)
    (h.duo_wired a b) (h.duo_wired a b')
    (a.trim.tensor b.trim) (a.trim.tensor b'.trim)
    (Eventually.of_forall fun i => M.mult_wl i _ (g.val i))).mp
    (Paid.wl l b.trim b'.trim a.trim hg)

theorem static_iso (d : Bool) (a' : Port U A p') {f : Tape M p p'}
    (hf : (mealMap U L f).IsIso) : (mealMap U L (static d f q)).IsIso :=
  match d with
  | false => h.wr_iso a b l a' hf
  | true => h.symm.wl_iso b a l a' hf

theorem dyn_iso (d : Bool) (b' : Port U B q') {g : Tape M q q'}
    (hg : (mealMap U L g).IsIso) : (mealMap U L (dyn d p g)).IsIso :=
  match d with
  | false => h.wl_iso a b l b' hg
  | true => h.symm.wr_iso b a l b' hg

end Harbor

