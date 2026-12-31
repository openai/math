module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Levy
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


def Fees (s : Station I) (o : Office M D) (h : Heading D ι)
    {n : ℕ} (X : Board M D n) :=
  ∀ u z (e : Edge u z), Earn s o h (X.obj u) (X.obj z) false (X.map e.le)

variable {n : ℕ} {X : Board M D n}

namespace Firm
variable (v : Firm s o h B)
include v

lemma fees (up : ClearSky s o h)
    (ok : ∀ u, FreeParcel s (X.obj u)) (c : X.Comm s.U) (w : Fees s o h X)
    {u z} (e : u ≤ z) :
    Earn s o h (X.obj u) (X.obj z) false (X.map e) := by
  let P t := ∀ l : u ≤ t, Earn s o h (X.obj u) (X.obj t) false (X.map l)
  refine roll (P := P) ?_ ?_ z e (le_refl z) e
  · intro
    exact v.still (ok _) (ok _) rfl
  · intro a b d t _ ih _
    exact (v.compose up (ok _) (ok _) (ok _) (ih d) (w _ _ t)).same (c.seq _ _)

lemma still_slow (hp : FreeParcel s p) (hq : FreeParcel s q)
    (le : p.tag.width ≤ q.tag.width) (d : h.relax p.tag.yaw q.tag.yaw) :
    Earn s o h p q false f := by
  intro _ x a b c
  refine v.growth (dressed hp a b) (dressed hq a c) (add_le_add le_rfl le) ?_
  show h.eff ((x.sheet.tag.yaw+_)-(_+_))
  rwa [add_sub_add_left_eq_sub]

end Firm

variable {e : Edict M D ι}

/-- Authorization of invitations reduces to shot and convoy edge fees. -/
structure Field (e : Edict M D ι) (o : Office M D) (B : Kite.Provider M) : Prop where
  firm : Firm e.st o e.head B
  sky : ClearSky e.st o e.head
  shot (k : Bool) (p : Sheet M.N D) (f : Shot M p.box) : FreeParcel e.st p → e.fired k p f → Earn e.st o e.head 1 p k f
  convoy {n : ℕ} (c : Convoy M D n) : e.loom.Candidate c → Fees e.st o e.head c.board

namespace Field
variable (v : Field e o B)
include v

omit [Serre.Available] v in
-- Also in PIT.Candidate (which imports the upper-level tester).
private lemma commute {c : Convoy M D n} (h : e.loom.Candidate c) : c.board.Comm e.st.U where
  id _ := by
    filter_upwards [h.sound] with i s j
    unfold MX.val MX.id Convoy.board Mat.id
    dsimp only
    congr 1
    funext k
    rw [(s k).1.id,Ent.wl_id]
  seq d t := by
    filter_upwards [h.sound] with i s j
    unfold MX.seq MX.val Convoy.board
    dsimp only
    rw [Mat.rows_seq_rows]
    congr 1
    funext k
    rw [← (s k).1.seq j d t, Ent.wl_seq]
    rfl

lemma inv (u : e.loom.Inv k p q f) (hp : FreeParcel e.st p) (hq : FreeParcel e.st q) :
    Earn e.st o e.head p q k f := by
  cases u with
  | static t => exact v.firm.still hp hq t
  | convoy c h d =>
    exact v.firm.fees v.sky (fun u => (h.ok u).free) (commute h) (v.convoy c h) d
  | extra u =>
    cases u with
    | shot a => exact v.shot _ _ _ hq a
    | @relief d a =>
      exact v.firm.still_slow hp hq le_rfl (by show e.head.eff (0 - -d); simpa)

lemma earns (u : e.program.Go k p q f) (hp : FreeParcel e.st p) (hq : FreeParcel e.st q) :
    Earn e.st o e.head p q k f := by
  have ok (p) (a : e.program.ok p) : FreeParcel e.st p :=
    (show e.loom.OK p from a).free
  induction u with
  | invited a => exact v.inv a.1 hp hq
  | zero a => exact .zero a
  | id => exact v.firm.still hp hp rfl
  | soft _ i => exact v.firm.soften hq (i hp hq)
  | add _ _ i j => exact .add (i hp hq) (j hp hq)
  | smul d _ i => exact v.firm.scale hq (i hp hq) d
  | seq a _ _ i j =>
    have o := ok _ a
    exact v.firm.compose v.sky hp o hq (i hp o) (j o hq)
  | wl a b c _ i =>
    exact v.firm.levy v.sky (ok _ a) (ok _ b) (ok _ c) hp hq (i (ok _ a) (ok _ b))

lemma admits : (o.lease e.st).Admits e where
  growth _ _ _ l m le d _ :=
    v.firm.honor l m (v.firm.growth l.1 m.1
      (l.1.choose_spec.approaches.le_of_le m.1.choose_spec.approaches le) d)
  go x _ _ _ _ a b c hp hq l m u :=
    v.firm.paygo hp.free hq.free (v.earns u hp.free hq.free) x a b c l m

end Field

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
