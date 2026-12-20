module

public import OAI.NumberTheory.ShaFiniteness.Cross.Cost
public import OAI.NumberTheory.ShaFiniteness.Cross.Mesh
public import OAI.NumberTheory.ShaFiniteness.Tape.Overlap

/-!
# Setup for crossing on a folded square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p : Nat.Primes} (R : S.Dose p) (s : S.menu)

namespace FS.Dose

abbrev cutSec (w) := S.tape.sol R.hist w

abbrev sections (w) :=
  (S.V w).sub (R.cutSec w) ((S.tape.neutral_sol R.hist w).good)

/-- Input from folding. -/
structure Facts : Prop where
  ev_le {X} : S.Fine X → ∀ w, (S.ev s w).map (S.tape.sat X w) ≤ S.view s X
  reaches {r w} (h : r + s.val.width ≤ w) :
    let X := S.tape.hn R.hist r
    S.view s X ≤ (S.ev s w).map (S.tape.sec R.hist X w)
  eval (w) : (R.sections w).Integral (R.can s w) ((S.ev s w).comp (R.cutSec w).incl)
  gate (w) {k} (h : R.Fixed k) :
    (R.can s w).Integral (R.can s w) ((S.slot s).vert (Op.gate k))
  unit {q} (hne : q ≠ p) (d w w' : ℝ) (v : FinEmb D.K p) :
    ∃ g, (R.can s w).Spec (R.can s w') ((S.slot s).vert (D.pow q d)) ⟨p,v⟩ g
  top (w) :
    (R.can s w).mass = ((S.slot s).can w).mass + s.val.nu * len R.price

end FS.Dose

namespace Cross

structure Run (q : Nat.Primes) (d : ℝ) extends Mesh d where
  ne : q ≠ p
  long : R.hist.cost + s.val.width ≤ toMesh.T
  facts : R.Facts s

namespace Run
variable {R s} {q : Nat.Primes} {d : ℝ} (r : Run R s q d)

lemma long' : R.hist.cost ≤ r.T :=
  (le_add_of_nonneg_right s.val.width_pos.le).trans r.long

lemma step_eq (i : Fin r.grid.n) : r.time i.succ + d = r.time i.castSucc :=
  (r.step i).symm

include r in
lemma away : R.hist.At (fun v => v.1 ≠ q) :=
  R.hist_at.imp fun _ h => h ▸ r.ne.symm

abbrev Time := Fin (r.grid.n+1)

abbrev B (j : r.Time) := R.sections (r.time j)
abbrev X (j : r.Time) := R.cutSec (r.time j)

abbrev includeMap (j : r.Time) : (r.B j).obj ⟶ₒ (S.V (r.time j)).obj :=
  (r.X j).incl

abbrev ev (j : r.Time) : (r.B j).obj ⟶ₒ (S.slot s).obj :=
  (S.ev s (r.time j)).comp (r.includeMap j)

lemma vol (j) : (r.B j).obj.vol = len (r.X j) := (r.X j).vol_sub

lemma vol_last : (r.B (.last _)).obj.vol = 0 := by
  rw [r.vol]
  apply le_antisymm ((r.X _).len_le_vol.trans ?_) (r.X _).len_nonneg
  rw [S.V_vol, r.toMesh.time_last, max_self]

lemma vol_zero [BasicPriceTheory] : (r.B 0).obj.vol = len R.price + r.T := by
  rw [r.vol, X, FS.Dose.cutSec, r.toMesh.time_zero, S.tape.len_sol R.hist r.long', R.deg_top]

end Run
end Cross
end OAI.NumberTheory.ShaFiniteness
