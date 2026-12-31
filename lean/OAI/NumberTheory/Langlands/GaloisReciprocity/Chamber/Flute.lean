module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coupon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bath
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.BathOps

/-!
# Many marker pipes on a station

Lift recurrence certificates and coupons to endpoints on a marker bank
of any fixed size.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale}

structure Flute (m : Modem E) (s : Scale) (ι : Type) extends Station m s where
  pad : Alphabet

variable {ι : Type} [Finite ι]
namespace Flute
variable (f : Flute m s ι)

abbrev bank (pane : Type) : Bank m.R ι :=
  ⟨m.pack s, f.g.S, f.T, m.foyer s, pane⟩
abbrev b := f.bank Unit
abbrev Label := f.b.Label
abbrev Case := f.b.Mkr.prod f.pad
abbrev Big := f.a.A.prod f.Case
abbrev Tag := f.g.S.Flag f.Label

def plug : Port f.Label f.Big :=
  f.toStation.p.prod (.left _ _)

variable [DecidableEq ι] (j : ι)

def pipe : Port (m.duo s) f.Label :=
  (Port.refl _).prod (f.b.g.coord j)

def toot (q : Side) (i : f.g.Addr) : f.Tag :=
  f.g.S.run (f.pipe j) (f.ping q i)

def button (i : f.g.Addr) (z : m.Mark s) : Equiv.Perm (m.foyer s) :=
  Equiv.addRight (f.f.col i z)


lemma toot_eq (q i) :
    f.toot j q i = f.g.S.run ((f.pipe j).engage (f.action q i)).port
      (f.b.axis j (Thermal.polarity q) ()) := by
  rw [toot, Station.ping, Thermal.run_tag]
  unfold Thermal.target
  rw [Port.trans_assoc, ← Port.trans_engage, ← Port.trans_assoc, ← Thermal.run_tag]
  simp [pipe, Bank.axis, Bank.marker, Thermal.run_tag]

variable {pane : Type} (addr : pane → f.g.Addr)

lemma row (k : pane) :
    (f.bank pane).row j (fun i => f.f.row (addr i)) k = f.toot j .low (addr k) := by
  have e : (f.pipe j).engage (f.action .low (addr k)) =
      f.b.shift (fun y => Pi.single j (f.f.row (addr k) y)) := by
    apply Lab.Gate.ext
    rintro ⟨y,z⟩
    apply Prod.ext
    · rfl
    let a : f.b.g.S := f.f.row (addr k) y
    change Function.update z j (z j - a) = z - Pi.single j a
    funext l
    by_cases h : l = j <;> simp [h]
  rw [toot_eq, e]
  rfl

lemma col (k : pane) :
    (f.bank pane).col j (fun i => f.button (addr i)) k = f.toot j .high (addr k) := by
  have e : (f.pipe j).engage (f.action .high (addr k)) =
      f.b.kick j (f.button (addr k)) := by
    apply Lab.Gate.ext
    rintro ⟨y,z⟩
    change (_, Function.update z j (z j)) = ((Equiv.addRight _).symm _, _)
    simp only [Function.update_eq_self, Equiv.addRight_symm_apply, ← sub_eq_add_neg]
    rfl
  rw [toot_eq, e]
  rfl

end Flute

lemma run_draw {S : Static} {p : Type} [Fintype p] {X : Scene S p} (h : X.Sound)
    {A B : Alphabet} (w : Port A B) (d : p → S.Flag A) :
    X.run w (X.draw d) = X.draw (fun i => S.run w (d i)) := by
  rw [← h.route_const, h.route_draw]

namespace Flute
variable (f : Flute m s ι)

def move (g : f.b.Auto) (d : f.Tag) : f.Tag :=
  f.g.S.run (f.b.substGate g).port d

def mount (d : f.Tag) := f.g.S.run f.plug d

def collar (g : f.b.Auto) : f.Case.Gate f.Case :=
  (f.b.g.substitution g).prod (Lab.Gate.refl _)

def fold (g : f.b.Auto) : f.Big.Gate f.Big :=
  (Lab.Gate.refl _).prod (f.collar g)

def bath := f.g.S.run (.left _ f.pad) f.b.bath

lemma fold_mount (g) (d) :
    f.g.S.run (f.fold g).port (f.mount d) = f.mount (f.move g d) := by
  unfold mount move
  rw [← Rack.run_trans, ← Rack.run_trans]
  congr 1

lemma collar_bath (g) : f.g.S.run (f.collar g).port f.bath = f.bath := by
  unfold bath
  rw [← Rack.run_trans]
  have e : (Port.left _ _).trans (f.collar g).port =
      (f.b.g.substitution g).port.trans (.left _ _) := by
    rfl
  rw [e, Rack.run_trans, Bank.bath, Thermal.substitution_bath]

variable [DecidableEq ι]

lemma coupon (j : ι) {l a c ε} (h : f.Offers f.pad l a c ε)
    {b} (v : (f.low b).Sound) (m : s.Mid b) (len : l ≤ b.band.len) (g : f.b.Auto) (q) :
    Coupon (f.g.F.fee _) ((f.low b).draw fun i => f.mount (f.move g (f.toot j q i)))
      a (c*formatCost b) ε := by
  have z := (h q b m len).run
    ((((f.pipe j).trans (f.toStation.p.prod (.refl _))).prod (.refl _)).trans
      (Lab.Gate.assoc _ _ _).port)
  have u := z.run (f.fold g).port
  erw [run_draw v, run_draw v, run_draw v] at u
  simp_rw [← f.fold_mount]
  unfold mount toot
  simp only [← Rack.run_trans] at u ⊢
  exact u


end Flute

variable {R : Type} [CommRing R] (g : DigitPack R) [DecidableEq ι]

abbrev Others (j : ι) := { l // l ≠ j }

namespace DigitPack

def insert (j : ι) : (g.Solo.prod (g.Mark (Others j))).Gate (g.Mark ι) :=
  ⟨(Equiv.piSplitAt j (fun _ => g.S)).symm, trivial⟩

lemma insert_left (j : ι) :
    (Port.left _ _).trans (g.insert j).port = g.coord j := by
  apply Port.ext
  intro z w
  apply (g.insert j).symm.injective
  change (g.insert j).symm (g.insert j (w, fun l => z l)) =
    (Function.update z j w j, fun l : Others j => Function.update z j w l)
  simp
  congr 1
  funext l
  exact (Function.update_of_ne l.property _ _).symm

lemma bath_insert [Finite R] {S} (T : Thermal S) (j : ι) :
    S.run (g.insert j).port (S.screen.adjoin (T.bathSolo g) (T.bath g _)) =
      T.bath g _ :=
  T.prod_lag g.strip _ _ _ (fun k x y => by
    rw [g.agree_strips, g.agree_strips]
    constructor
    · intro h
      exact ⟨h j, fun l => h l⟩
    · intro h l
      by_cases e : l = j
      · subst l; exact h.1
      exact h.2 ⟨l,e⟩)


end DigitPack

section
variable {A B C : Alphabet} {S : Static} (X : Screen S)
variable (x D H : X.Flag A) (y : S.Flag B)

lemma debit_run (p : Port A B) : debit (X.run p x) (X.run p D) (X.run p H) = debit x D H := by
  simp only [debit, Rack.pair_run]

lemma fall_run (p : Port A B) : fall (X.run p x) (X.run p D) (X.run p H) = fall x D H := by
  simp only [fall, ← Rack.run_add, debit_run]

lemma debit_adjoin (opp : D+H=0) :
    debit (X.adjoin x y) (X.run (.left A B) D) (X.run (.left A B) H) = debit x D H := by
  have e := Score.mean_add D.l2.l1 H.l2.l1
  rw [←Score2.toScore_add, opp, Score2.toScore_zero, Score.mean_zero] at e
  simp only [debit, ← Screen.adjoin_zero, Screen.pair_adjoin]
  simp
  linear_combination y.mean * e

lemma fall_adjoin (opp : D+H=0) :
    fall (X.adjoin x y) (X.run (.left A B) D) (X.run (.left A B) H) = fall x D H := by
  simp only [fall, ← Screen.adjoin_add_left, debit_adjoin _ _ _ _ _ opp]

end


namespace Flute
variable (f : Flute m s ι) (j : ι)

abbrev ice (q : Side) : f.Tag := f.b.axis j (-Thermal.polarity q) ()

abbrev rem : Alphabet := f.b.g.Mark (Others j)

def join : Port ((f.a.A.prod (m.pack s).Solo).prod (f.rem j)) f.Big :=
  (Lab.Gate.assoc _ _ _).port.trans
    ((Port.refl _).prod (((m.pack s).insert j).port.trans (.left _ _)))

def mouth := (Port.left _ _).trans (f.join j)

private lemma mouth_eq :
    f.mouth j = (Port.refl _).prod (((m.pack s).coord j).trans (.left _ _)) := by
  rw [← DigitPack.insert_left]
  rfl

lemma mount_toot (q i) : f.mount (f.toot j q i) =
    f.g.S.run (f.mouth j) ((f.drum q).sparkle (f.strike q i)) := by
  rw [mount, toot, mouth_eq, f.sparkle_eq, ← Rack.run_trans, ← Rack.run_trans]
  rfl

lemma mount_ice (q) :
    f.mount (f.ice j q) = f.g.S.run (f.mouth j) (f.drum q).ice := by
  rw [mouth_eq, mount, ice, Bank.axis, Bank.marker, Tambour.ice, Thermal.tag]
  rw [← Rack.run_trans, ← Rack.run_trans, ← Rack.run_trans]
  simp only [plug, Port.right_prod]
  rfl

lemma toot_opp (q i) : f.toot j q i + f.ice j q = 0 := by
  suffices f.mount (f.toot j q i) + f.mount (f.ice j q) = 0 by
    rw [mount, mount, ← Rack.run_add, ← f.g.S.run_zero f.plug] at this
    exact (f.g.S.run_injective _) this
  rw [mount_ice,mount_toot,←Rack.run_add,f.opp, Rack.run_zero]


lemma echo {b} (h : (f.low b).Sound) (q : Side) :
    let X := f.low b
    let x := X.base f.bath
    let D := X.draw (fun i => f.mount (f.toot j q i))
    let C := X.play (f.mount (f.ice j q))
    debit x D C = f.bill q b ∧ fall x D C = f.dim q b := by
  intro X x D C
  let t := f.drum q
  let k := f.strike q
  have d : D = X.run (f.mouth j) (t.note X k) := by
    rw [Tambour.note, run_draw h]
    simp only [D, f.mount_toot]
    rfl
  have c : C = X.run (f.mouth j) (t.low X) := by
    rw [Tambour.low, ← Screen.play_run]
    exact congrArg X.play (f.mount_ice j q)
  let y := f.T.bath (m.pack s) (Others j)
  have e : x = X.run (f.join j) (X.adjoin (X.base t.seed) y) := by
    rw [join, Rack.run_trans, Stage.base, Screen.assoc_adjoin, Screen.run_prod_adjoin,
      Rack.run_refl, Rack.run_trans]
    have ds : t.seed = f.T.bathSolo (m.pack s) := rfl
    rw [ds, DigitPack.bath_insert]
    rfl
  have o : t.note X k + t.low X = 0 :=
    Tambour.Good.opp_note k h (f.opp q)
  simp only [d,c,e,mouth,Rack.run_trans, debit_run,fall_run,
    debit_adjoin _ _ _ _ _ o, fall_adjoin _ _ _ _ _ o]
  exact ⟨rfl,rfl⟩


omit [DecidableEq ι] in
lemma bell {P : Season m} (h : f.Valid P) (b : Box) :
    let X := f.low b
    let D := fun t => X.play (f.mount (f.b.hidden t ()))
    debit (X.base f.bath) (D 1) (D (-1)) ≤ 1/s.M := by
  intro X D
  let d t := f.T.tag f.toStation.p t
  have e (t) : D t = X.run (.left _ _) (X.play (d t)) := by
    simp only [D, mount, Bank.hidden, Thermal.run_tag, plug, Port.left_prod]
    rw [← Thermal.run_tag, Screen.play_run]
  rw [e,e,Stage.base,debit_adjoin]
  · refine le_trans ?_ h.muted.meter
    have z := h.sound.upright_reduce (x := f.g.box .low b) (box_mass_pos ..)
    exact sub_le_sub (neg_le_neg (z.le_pair_play _ _)) (z.le_pair_play _ _)
  · simp [← Screen.play_add, d, Thermal.add_tag]

end Flute
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

