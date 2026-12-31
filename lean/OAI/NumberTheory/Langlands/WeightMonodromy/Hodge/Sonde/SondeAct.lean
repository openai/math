module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Views
public import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic

/-!
# In the panel

At broad and (sometimes) center width, we can isometrically
play out active flags in macro Panel space. Here we set up these
"acts", also the two frames of Panel labels and some static labels.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
open Sight ArithmeticGeometry.Langlands.Adic EN _root_.Filter Blocks
open scoped _root_.Topology

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r}
variable (S : Sonde B t J i) {u : ℕ → PosReal}

abbrev Page (_ : Sonde B t J i) (n) := B.Tape (t.s n) J
abbrev point (S : Sonde B t J i) (n) := BookPoint (S.Page n)

@[implicit_reducible] def helpers (j : Fin B.r) : Batch t.u where
  shares n := (S.file n).h.batch j
  tendsto_total := tendsto_const_nhds.congr fun n => ((S.file n).h.total j).symm

abbrev hi (j : Fin B.r) (n : ℕ) : Type := (S.helpers j).shares n
abbrev lo (j n) := (S.file n).lows j

def route (j) : Route S.M.G S.M.H (S.helpers j) :=
  fun n => (S.file n).h.line j

abbrev helperPatch (j) := S.M.L.patch (S.route j)
abbrev highLabel (j n) := (S.file n).h.label j
abbrev lowLabel (j n) := (S.file n).label j

def swing (l : S.C.L) (n) (a : S.C.M n) : Equiv.Perm (S.Page n) :=
  shear ((S.file n).m.row i (l n) a)

def posF (n) : S.point n := (B.cordX (t.s n) J).pos.point
def negF (n) : S.point n := (B.cordX (t.s n) J).neg.negPoint
def posB (n) : S.point n := (B.high (t.s n) J).base.point
def posL (n) : S.point n := ((S.C.skins n).lowStripe J).full.point
def posV (n) : S.point n := ((equip_suffY (S.C.skins n).y.pattern).read).point

def posH (j : B.X) (n) (a : S.hi j.1 n) : S.point n :=
  ((S.highLabel j.1 n a).cord (S.C.skins n) j.2 J).pos.point

def negO (j : B.X) (n) (a : S.lo j.1 n) : S.point n :=
  ((S.lowLabel j.1 n a).cord (S.C.skins n) j.2 J).neg.negPoint

structure Act (u : ℕ → PosReal) where
  scene (n) : Scene (S.cab n).signals (S.file n).m (S.file n).h (u n)

abbrev here : S.Act S.W := ⟨fun n => (S.file n).scene⟩
abbrev there (h : ∀ n, (t.s n).kx = (t.s n).ky) : S.Act S.v :=
  ⟨fun n => (S.file n).center (h n)⟩

namespace Act
variable {S} (A : S.Act u)

abbrev P : Panel.Session t.u S.Page :=
  .ofNormal t.u (fun n => (A.scene n).P)

lemma mass : A.P.mass = 1 :=
  A.P.mass_eq (tendsto_const_nhds.congr fun n => (A.scene n).P.len_X.symm)

lemma rate (n) : (A.P.P n).rate = (t.s n).rate p := (A.scene n).P.rate_eq

def views : Views A.P (fun n => (S.cab n).signals) S.M.L u where
  view n := (A.scene n).view
  unit n := (A.scene n).P.len_X

abbrev see := A.views.showFlag

def H (j) : A.P.Layouts (S.hi j) := fun n => (A.scene n).helper j

lemma clean_H (j) : A.P.Clean (A.H j) :=
  .of_rate S.small (.of_forall fun n => (A.scene n).defect j)

lemma lanes_H (j) : A.views.Lanes (S.route j) (A.H j) :=
  .of_forall fun n => (A.scene n).lane j

include A in
lemma full_H (j) : S.M.L.Full (S.route j) u :=
  (A.lanes_H j).clean_iff.mp (A.clean_H j)

abbrev F := A.P.book S.posF
abbrev N := A.P.book S.negF
abbrev base := A.P.book S.posB
abbrev L := A.P.book S.posL
abbrev V := A.P.book S.posV

abbrev high (j : B.X) := A.P.eval (A.H j.1) (S.posH j)

variable {α : ℕ → Type}

lemma tape_mass (n) : (A.P.P n).rate * logCard (S.Page n) = Nat.card (B.Ax J) := by
  rw [A.rate, t.log_grid p (B.Ax J)]
  change ((t.film p).R n)⁻¹ * _ = _
  rw [mul_left_comm, inv_mul_cancel₀, mul_one]
  exact ((t.film p).pos n).ne'

lemma calm_read (x : ∀ n, α n → Reading (S.Page n)) :
    A.P.Calm (fun n j => (x n j).point) := by
  apply Panel.Session.Calm.of_energy (A := Nat.card (B.Ax J))
  refine .of_forall fun n j => ?_
  rw [← A.tape_mass n]
  apply mul_le_mul_of_nonneg_left _ (A.P.P n).rate_nonneg
  have h := (x n j).negPoint.energy_nonneg
  rw [Reading.energy_negPoint] at h
  rw [Reading.energy_point]
  exact sub_nonneg.mp h

lemma calm_neg (x : ∀ n, α n → Reading (S.Page n)) :
    A.P.Calm (fun n j => (x n j).negPoint) := by
  apply Panel.Session.Calm.of_energy (A := Nat.card (B.Ax J))
  refine .of_forall fun n j => ?_
  rw [← A.tape_mass n, Reading.energy_negPoint]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (x n j).part.mass_nonneg) (A.P.P n).rate_nonneg

lemma mild_read (x : ∀ n, Reading (S.Page n)) :
    A.P.Mild (fun n => (x n).point) :=
  (A.calm_read fun n (_ : Unit) => x n).mild (fun _ => ())

lemma mild_F : A.P.Mild S.posF := A.mild_read _
lemma mild_B : A.P.Mild S.posB := A.mild_read _
lemma mild_L : A.P.Mild S.posL := A.mild_read _
lemma mild_V : A.P.Mild S.posV := A.mild_read _
lemma mild_N : A.P.Mild S.negF :=
  (A.calm_neg fun n (_ : Unit) => (B.cordX (t.s n) J).neg).mild (fun _ => ())

lemma calm_H (j) : A.P.Calm (S.posH j) := A.calm_read _
lemma calm_O (j) : A.P.Calm (S.negO j) := A.calm_neg _

end Act

abbrev P := S.here.P

def O (j) : S.P.Layouts (S.lo j) := fun n => (S.file n).low j

lemma clean_O (j) : S.P.Clean (S.O j) :=
  .of_rate S.small (.of_forall fun n => (S.file n).low_defect j)

abbrev low (j : B.X) := S.P.eval (S.O j.1) (S.negO j)

def main (l : S.C.L) : S.P.Layouts S.C.M := fun n => (S.file n).main (l n)

lemma clean_main (l) : S.P.Clean (S.main l) :=
  .of_rate S.small (.of_forall fun n => (S.file n).main_defect _)

lemma lanes_main (l) : S.here.views.Lanes (S.M.rotate l) (S.main l) :=
  .of_forall fun n => (S.file n).main_lane _

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
