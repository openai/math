module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch

/-!
# Verification through monitors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {C : Ac.{0}} [Abel C]

namespace Screen

structure Checks (e : Edict M D ι) (S : Screen M D e.st.U C) : Prop where
  primitive {n : ℕ} (X : Board M D n) (x : Context M D) :
    e.program.Runs X → e.program.cube X →
    x.OK e.st → (∀ v, x.Use e.st (X.obj v).box.use) →
    (X.wl x.sheet).Live e.head → ∀ k, S.clear (X.wl x.sheet) k
  launch (l : Launch M D) (x : Context M D) :
    (∃ a b, l.OK e a b) →
    x.OK e.st → x.Use e.st l.all →
    (l.board.wl x.sheet).Live e.head → ∀ k, S.clear (l.board.wl x.sheet) k

def Late (e : Edict M D ι) (S : Screen M D e.st.U C) (a : Passage M D)
    (d : D) (z : ι → ℚ) (l : Launch M D) :=
  ∀ x : Context M D, x.OK e.st → x.Use e.st l.all →
    e.head.lab x.pre.tag = z →
    let B := (l.band d).wl x.sheet
    (∀ v, Band.Away v → e.head.Live (B.obj v).tag) →
      (∀ v w (h : Edge v w), Band.Away v → Band.Away w →
        a.pass false (B.obj v) (B.obj w) (B.map h.le)) ∧
      ∀ k, 3 ≤ k → S.clear B k

end Screen

variable {e : Edict M D ι} {l : Launch M D} {d : D} {z : ι → ℚ}

variable [Serre.Available.{0}] in
theorem Office.Checks.screen {o : Office M D} (h : o.Checks e) :
    (o.screen e.st).Checks e where
  primitive X x r g u v w k := (o.gapFee_iff ..).mp (h.primitive X x r g u v w k)
  launch l x r u v w k := (o.gapFee_iff ..).mp (h.launch l x r u v w k)

variable [Serre.Available.{0}] in
theorem Office.Late.screen {o : Office M D} (h : o.Late e d z l) :
    (o.screen e.st).Late e (o.lease e.st) d z l := by
  intro x hx u ez B live
  obtain ⟨arrows, test⟩ := h x hx u ez live
  exact ⟨arrows, fun k hk => (o.gapFee_iff ..).mp (test k hk)⟩

namespace Monitor

private theorem level_away {n} (v : Vtx (n+1)) (h : 2 ≤ level v) : Band.Away v := by
  intro H
  have vfalse (i) : v (Fin.succ i) = false := congrFun H i
  rw [level, Fin.sum_univ_succ] at h
  cases e : v 0 <;> simp [vfalse, e] at h

variable {r : Reader M D} {a : Passage M D} {P : Sheet M.N D → Prop} {S : Screen M D e.st.U C}
  (m : Monitor S r a P) (h : ∀ {p}, Lit e.st e.head p → P p)

private theorem tilt {s : Station I} {r} {p : Sheet M.N D} (hp : Parcel M s r p) (d) :
    Parcel M s r (p.tilt d) where
  allowed := hp.allowed
  approaches := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using hp.approaches
  term := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using hp.term
  usage := hp.usage
  bound := hp.bound

include m h

theorem verified (v : a.Valid e) (c : S.Checks e) : r.Verified e where
  primitive X x run cube hx u live k := by
    refine (m.clear _ ?_ ?_ k).mpr (c.primitive X x run cube hx u live k)
    · exact fun i => h (hx.lit (Loom.OK.toParcel (run.ok i)) (u i) (live i))
    · exact fun i j le => v.go x hx (u i) (u j) (run.ok i) (run.ok j)
        (live i) (live j) (run.go le)
  launch l x ok hx u live k := by
    refine (m.clear _ ?_ (v.launch l x ok hx u live) k).mpr (c.launch l x ok hx u live k)
    obtain ⟨_,_,ok⟩ := ok
    exact fun i => h (hx.lit (ok.parcel i) (u.mono (.of_forall (l.use_subset_all i))) (live i))
  via := ⟨a, v, m.reads h⟩

theorem late (ok : ∃ r b, l.OK e r b) (c : S.Late e a d z l) : r.Late e d z l := by
  intro x hx u ez B live k hk
  obtain ⟨pass, test⟩ := c x hx u ez live
  refine (m.clear_on B Band.Away ?_ pass k (fun i hi _ => level_away i (by omega))).mpr (test k hk)
  obtain ⟨_,_,ok⟩ := ok
  intro i hi
  exact h (hx.lit (tilt (ok.parcel (Fin.tail i)) (if i 0 then -d else 0))
    (u.mono (.of_forall (l.use_subset_all _))) (live i hi))

end Monitor

namespace Office.Laws

variable [Serre.Available.{0}] {o : Office M D} (h : o.Laws e)

include h

variable (pad : 0 ≤ e.st.pad) (v : e.head.Valid e.st.F)
include pad v

theorem reads :
    (o.lease e.st).Reads (o.reader e.st.U) e.st e.head :=
  (o.monitor e.st h.rules).reads (Lit.valuable pad v)

theorem verified : (o.reader e.st.U).Verified e :=
  (o.monitor e.st h.rules).verified (Lit.valuable pad v) h.valid h.toChecks.screen

theorem late (ok : ∃ r b, l.OK e r b) (c : o.Late e d z l) :
    (o.reader e.st.U).Late e d z l :=
  (o.monitor e.st h.rules).late (Lit.valuable pad v) ok c.screen

variable (g : o.ClearGlass) (f : ∀ {p}, Valuable e.st e.head p → o.FullWindow e.st p)
include g f

theorem reads_glass :
    (o.lease e.st).Reads (o.toViewer.reader e.st.U) e.st e.head :=
  (o.glassMonitor e.st g h.rules f).reads (Lit.valuable pad v)

theorem verified_glass : (o.toViewer.reader e.st.U).Verified e :=
  (o.glassMonitor e.st g h.rules f).verified (Lit.valuable pad v) h.valid h.toChecks.screen

theorem late_glass (ok : ∃ r b, l.OK e r b) (c : o.Late e d z l) :
    (o.toViewer.reader e.st.U).Late e d z l :=
  (o.glassMonitor e.st g h.rules f).late (Lit.valuable pad v) ok c.screen

end Office.Laws

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
