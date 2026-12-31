module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Layout
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Trials

/-!
# Active players
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R}
  (a : Tune Q)

abbrev Player := Option a.Main

variable [Finite R] (i : ℕ)

def home : a.Player → Desk t
  | some _ => a.c.d i
  | none => (a.rig i).tank.e

def gate : (p : a.Player) → (a.home i p).Push (a.d i)
  | some p => a.leaf i p
  | none => (a.rig i).hose

lemma apart {p q} (h : p ≠ q) : Desk.Fusion (a.gate i p) (a.gate i q) := by
  cases p <;> cases q
  · exact (h rfl).elim
  · exact (a.leaf_reserve ..).symm
  · exact a.leaf_reserve ..
  · exact (a.main_stack i).apart (fun e => h (congrArg some e))

def native : (p : a.Player) → Blade R a.c.k (a.home i p)
  | some _ => a.c.x i
  | none => (a.rig i).reserve

def unit : a.Player → ℝ
  | some _ => a.c.q i
  | none => a.n * a.c.q i

omit [Finite R] in
lemma unit_pos (p) : 0 < a.unit i p := by
  cases p
  · exact mul_pos (Nat.cast_pos.mpr a.np) (a.c.pos _)
  · exact a.c.pos _

lemma native_sharp (p) :
    (a.native i p).Sharp Q.c Q.r a.c.l (a.unit i p) (a.c.o * a.unit i p) := by
  cases p
  · exact (a.rig i).sharp
  · exact a.c.sharp i

def x (p) := (a.native i p).push (a.gate i p)

abbrev C (p) := (a.x i p).C

lemma sharp (p) : (a.x i p).Sharp Q.c Q.r a.c.l (a.unit i p) (a.c.o * a.unit i p) :=
  (a.native_sharp i p).push _

/-- Row event at one player. -/
def trial (p) (v : Q.Row) := (a.x i p).trial (a.unit i p) a.e a.c.u (a.row v)

/-- Full row event. -/
def pass (v) := ⨅ p, a.trial i p v

def totalPass := ⨆ v, a.pass i v

lemma pass_le (v p) : a.pass i v ≤ a.trial i p v := iInf_le _ _

lemma trial_strong (p v) : Strong (a.d i).toDesk (a.trial i p v) :=
  (a.sharp i p).trial ..

lemma pass_strong (v) : Strong (a.d i).toDesk (a.pass i v) :=
  Strong.iInf fun _ => a.trial_strong ..

lemma totalPass_strong : Strong (a.d i).toDesk (a.totalPass i) :=
  Strong.iSup (a.pass_strong i)

lemma trial_gate (p v) : a.trial i p v =
    (a.gate i p).f ((a.native i p).trial (a.unit i p) a.e a.c.u (a.row v)) :=
  Blade.trial_push ..

lemma trial_leaf (p v) : a.trial i (some p) v =
    (a.leaf i p).f ((a.c.x i).trial (a.c.q i) a.e a.c.u (a.row v)) :=
  a.trial_gate ..

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
