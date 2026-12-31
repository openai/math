module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tills
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Plug

/-!
# Jet flags and annual windows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

namespace Cord

variable {A : Aerial C} {a : A.Watt} (x : Cord v a)

lemma play_pull (t) (p) :
    x.play ((((A.sound v).shutter x.src).op t).pull p) =
      (((a.target.sound v).shutter x.tgt).op t).pull (x.play p) :=
  x.carry_pull x _ _ (fun i => x.linked_tau i _) _

lemma record_film (p : (A.sound v).Pic x.src) (t) :
    x.record (p.film t) = (x.record p).film t := by
  apply Snapshot.ext
  rw [Snapshot.val_film, record_val, record_val, Snapshot.val_film, play_inf,
    ← Mor.pull_bot, play_pull, play_bot, Mor.pull_bot]

def shaft (j : Shaft ((A.sound v).shutter x.src)) :
    Shaft ((a.target.sound v).shutter x.tgt) where
  win h := x.record (j.win h)
  rate := j.rate
  film h := by rw [← record_film, j.film h]
  lowers h k := by rw [← record_lower, j.lowers h k]
  length h := by rw [rk_record, j.length h]

def flag {d} (j : JetFlag ((A.sound v).shutter x.src) d) :
    JetFlag ((a.target.sound v).shutter x.tgt) d where
  u := j.u
  shaft p := x.shaft (j.shaft p)
  rate hp := j.rate hp
  zero hd := j.zero hd
  mono hp h := (x.record_le ..).mpr (j.mono hp h)

end Cord

namespace Estate

variable (X : Estate C V P v K F)

abbrev watt := (X.air.outer V).Watt

abbrev cord (a : X.watt) := (P.outer I).cord (v.outer V) a

end Estate

namespace Venue
variable [(V.prod U).CI] (o : Venue K)
variable {X Y Z : Estate C V P v K F}


def window (X : Estate C V P v K F) : BoxWindow V P v X.air (Fintype.card ι) where
  density := o.density X
  flags a := (X.cord a).flag (o.flag X)
  u _ := rfl

lemma deposit (a : X.watt) (t : P.Table) (p h) :
    t.deposit V ((o.window X).flags a) p h =
      a.record _ (t.deposit V (o.flag X) p h) :=
  Snapshot.ext (play_bill ..).symm

lemma welcome {D} (h : X.Matches o.z D) : (o.window X).Welcome D where
  natural a t p g := by
    unfold BoxWindow.plain
    rw [o.deposit]
    have h' := o.deposit (X := X) (X.air.outer V).off t p g
    rw [Aerial.record_off] at h'
    exact congrArg _ h'.symm
  settle a {t hi H} hex := by
    have h' := o.settlement h hex
    refine ⟨h'.H_pos, fun p => ?_, ?_⟩
    · change t.deposit V _ p _ ≤ _
      rw [o.deposit]
      exact (a.record_le ..).mpr (h'.pay p)
    · intro dust q hd p hp
      change _ ≤ t.deposit V _ p _ ⊔ _ ⊔ _
      rw [o.deposit, ← Aerial.Watt.record_lower, ← Aerial.Watt.record_sup,
        ← Aerial.Watt.record_sup, Aerial.Watt.record_le]
      exact h'.recover hd hp

lemma window_pair {s} (h : X.Couple Y Z s) :
    (o.window X).Pair (o.window Y) (o.window Z) (s.outer V) := by
  intro a b c f
  constructor
  · intro p q r hp hq hr w
    exact depot_power _ _ _ a b c f ((o.pair h).cost hp hq hr w)
  · intro u w hu hw L hL
    exact depot_power _ _ _ a b c f ((o.pair h).height hu hw hL)

end Venue

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
