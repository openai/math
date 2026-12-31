module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Steps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hull

/-! # Lifting columns and rows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

namespace Lift

section
variable [RelAPI]

def col (h : Lift X Y) (g : Lift X Z) : Lift X (Y.pair Z) :=
  (h.seq (mor Y (Y.pair Z) (fun _ => bip.inl))).add
    (g.seq (mor Z (Y.pair Z) (fun _ => bip.inr)))

def row (h : Lift X Z) (g : Lift Y Z) : Lift (X.pair Y) Z :=
  ((mor (X.pair Y) X (fun _ => bip.fst)).seq h).add
    ((mor (X.pair Y) Y (fun _ => bip.snd)).seq g)

lemma col_core (h : Lift X Y) (g : Lift X Z) :
    (h.col g).core = bip.lift h.core g.core :=
  congrArg₂ (fun i j => h.core ≫ₐ i + g.core ≫ₐ j)
    (Bridge.socketPair_inl _ Y.base Z.base) (Bridge.socketPair_inr ..)

lemma row_core (h : Lift X Z) (g : Lift Y Z) :
    (h.row g).core = bip.desc h.core g.core :=
  congrArg₂ (fun i j => i ≫ₐ h.core + j ≫ₐ g.core)
    (Bridge.socketPair_fst _ X.base Y.base) (Bridge.socketPair_snd ..)


lemma slot_col (h : Lift X Y) (g : Lift X Z) (w) (hf : l.SlotOK 0 f) :
    (h.col g).slot w f = bip.lift (h.slot w f) (g.slot w f) := by
  simp only [col, slot_add _ _ _ hf, slot_seq _ _ _ hf, slot_mor _ _ _ _ hf]
  exact congrArg₂ (fun i j => h.slot w f ≫ₐ i + g.slot w f ≫ₐ j)
    (Bridge.socketPair_inl _ (Y.pay w hf) (Z.pay w hf)) (Bridge.socketPair_inr ..)

lemma slot_row (h : Lift X Z) (g : Lift Y Z) (w) (hf : l.SlotOK 0 f) :
    (h.row g).slot w f = bip.desc (h.slot w f) (g.slot w f) := by
  simp only [row, slot_add _ _ _ hf, slot_seq _ _ _ hf, slot_mor _ _ _ _ hf]
  exact congrArg₂ (fun i j => i ≫ₐ h.slot w f + j ≫ₐ g.slot w f)
    (Bridge.socketPair_fst _ (X.pay w hf) (Y.pay w hf)) (Bridge.socketPair_snd ..)

variable {x : On X w} {y : On Y w} {z : On Z w}

lemma Plays.seq {h : Lift X Y} {g : Lift Y Z} {p q}
    (hh : h.Plays x y p) (hg : g.Plays y z q) :
    (h.seq g).Plays x z (p ≫ₐ q) := by
  rw [plays_iff]
  intro f hf
  rw [slot_seq _ _ _ hf, ← Mor.seq_assoc,hh.eq hf,Mor.seq_assoc,hg.eq hf,Mor.seq_assoc]

lemma Plays.add {h g : Lift X Y} {p q} (hh : h.Plays x y p) (hg : g.Plays x y q) :
    (h.add g).Plays x y (p + q) := by
  rw [plays_iff]
  intro f hf
  rw [slot_add _ _ _ hf,Mor.seq_add,Mor.add_seq,hh.eq hf,hg.eq hf]

lemma Plays.negate {h : Lift X Y} {p} (hh : h.Plays x y p) :
    h.negate.Plays x y (-p) := by
  rw [plays_iff]
  intro f hf
  rw [slot_negate _ _ hf,Mor.seq_neg,Mor.neg_seq,hh.eq hf]

lemma plays_identity (x : On X w) :
    (identity X).Plays x x (aid _) := by
  rw [plays_iff]
  intro f hf
  rw [slot_identity _ _ hf,Mor.seq_aid,Mor.aid_seq]

lemma Plays.row {h : Lift X Z} {g : Lift Y Z} {p q}
    (hh : h.Plays x z p) (hg : g.Plays y z q) :
    (h.row g).Plays (x.pair y) z (bip.desc p q) := by
  rw [plays_iff]
  intro f hf
  rw [slot_row _ _ _ hf,On.pair_ev]
  apply bip.ext_out <;> simp [hh.eq hf,hg.eq hf]

lemma Plays.col {h : Lift X Y} {g : Lift X Z} {p q}
    (hh : h.Plays x y p) (hg : g.Plays x z q) :
    (h.col g).Plays x (y.pair z) (bip.lift p q) := by
  rw [plays_iff]
  intro f hf
  rw [slot_col _ _ _ hf,On.pair_ev]
  apply bip.ext_in <;> simp [Mor.seq_assoc,hh.eq hf,hg.eq hf]
end

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
