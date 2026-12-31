module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseTape
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Uncorks
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseOps
import OAI.NumberTheory.Langlands.LatticeModifications.LiftRow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Release onto payloads off the receiving slots

Proof by shifted entries, with spectator on the left. On each cell of an
incoming matrix, postcomposing with release induces a fan (passive coproduct
projection on `wire p` followed by an iso on each cell). The iso is because
of solo slot-splitting at the shifted grade, since the grade of the spectator
minus the grade of the incoming row is still on the receiving slots.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter
open scoped Ac

variable {I : Type}
variable {x y : Finset ℕ}

namespace Machine

variable (M : Machine I) (i : I) (p q z : Pkt (M.N i) Grade)

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F} {R : Graded N Grade}
    {X Y : N} {g h : Grade}

private lemma whiskL_regrade (f : Car R A g X Y) (e : g = h) (Z : N) :
    (f.regrade e).whiskL Z = (f.whiskL Z).regrade e := by subst h; rfl

end

section

variable (t : Atom (M.N i) Grade)

private abbrev head : Atom (M.N i) Grade :=
  ⟨0, M.wire i p⟩

private abbrev cell (k : p.idx) :
    Ent (M.R i) (M.bench i).A (t.mul (head M i p)) (t.mul (p.term k)) :=
  ((M.release i p).at () k).wl t

private abbrev port (v : Grade) (a : Atom (M.N i) Grade) : M.N i :=
  a.aux ⊗ₒ (M.R i).v (a.g - v)

private abbrev spout (v : Grade) (k : p.idx) :
    (M.bench i).Arr (port M i v (t.mul (head M i p))) (port M i v (t.mul (p.term k))) :=
  (cell M i p t k).act (by rw [add_comm, sub_add_sub_cancel])

private lemma fan (solo : (M.R i).SoloSlot) (d : Disjoint x y) (a : p.Stays x)
    (b : t.g.Stays y) {v : Grade} (c : v.Stays y) (Z : M.N i) :
    (M.bench i).Fans Z _ (spout M i p t v) := by
  let n := (t.mul (head M i p)).g - v
  have hn : n.Stays y := (b.add Grade.stays_zero).sub c
  let D := (M.R i).v n
  apply (M.bench i).fans Z
    ((tRight D).mapBipro ((tLeft t.aux).mapBipro (M.wireBipro i p)))
  intro k
  have e : n + (p.term k).g = (t.mul (p.term k)).g - v := by
    change (t.g + 0 - v) + _ = (t.g + _) - v
    rw [add_zero, sub_add_eq_add_sub]
  let j := (tAssoc t.aux _ _).inv ▷ₐ D ≫ₐ (M.R i).join (t.aux ⊗ₒ (p.term k).aux) e
  have h : j.IsIso :=
    ((tRight D).map_isIso (tAssoc ..).inv_isIso).seq <|
      (tAssoc ..).hom_isIso.seq <|
        (tLeft _).map_isIso (solo d (a k) hn _)
  refine ⟨h.iso, ?_⟩
  unfold spout cell Ent.wl release Mat.at
  rw [Car.act_regrade, whiskL_regrade, Car.act_regrade]
  unfold Car.act Car.whiskL
  rw [Car.arr_mk, Car.arr_mk, Active.wl_passive, Active.wr_seq, Active.wr_passive,
    Active.wr_passive, Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq]
  rfl
end

private lemma compose_cell
    (g : Mat (M.R i) (M.bench i).A z (q.mul (.atom 0 (M.wire i p)))) (l j k) :
    ((g.seq ((M.release i p).wl q)).at l (j,k)).arr =
      (g.at l (j,())).arr ≫ₐ spout M i p (q.term j) (z.term l).g k := by
  have e : (M.release i p).wl q =
      Mat.cols (p := q.mul (.atom 0 (M.wire i p))) (q := q.mul p)
        (fun jk => (jk.1,())) (fun jk => cell M i p (q.term jk.1) jk.2) := by
    refine Mat.eq_cols _ _ _ ?_ ?_
    · rintro ⟨j,k⟩
      exact Mat.wl_same _ _ _ _ _
    · rintro ⟨j,⟨⟩⟩ ⟨k,l⟩ n
      exact Mat.wl_ne _ _ _ _ (by rintro rfl; exact n rfl)
  rw [e, Mat.seq_cols_at]
  rfl

private lemma backs_left
    (solo : (M.R i).SoloSlot) (d : Disjoint x y) (a : p.Stays x)
    (b : q.Stays y) (c : z.Stays y) :
    M.Backs i ((M.release i p).wl q) z := by
  have f l j := fan M i p (q.term j) solo d a (b j) (c l) (z.term l).aux
  refine ⟨?_, ?_, ?_⟩
  · intro g h eq
    refine Mat.ext fun l ⟨j,⟨⟩⟩ => Car.ext ((f l j).cancel fun k => ?_)
    rw [← compose_cell M i p q z, ← compose_cell M i p q z, eq]
  · intro g
    choose w hw using fun l j => (f l j).lifts (fun k => (g.at l (j,k)).arr)
    refine ⟨fun l j => Car.mk (w l j.1), Mat.ext fun l ⟨j,k⟩ => Car.ext ?_⟩
    erw [compose_cell]
    exact hw l j k
  · intro g r sp l
    rintro ⟨j,⟨⟩⟩
    refine (f l j).reflects fun k => ?_
    rw [← compose_cell M i p q z]
    exact sp ..

end Machine

lemma Tape.release_uncorks {M : Machine I} {U : UFrame I} {p : Batch M.N}
    (solo : M.SoloSlot U) (d : Disjoint x y) (a : p.Stays U x) :
    (Tape.release M p).mx.Uncorks U y := by
  refine MX.Uncorks.of_stable ?_
  intro q b
  have left : ((Tape.release M p).mx.wl q).CoreBeta U y := by
    refine MX.CoreBeta.mk_pointwise (fun r => ((clear_release _ U r).mx).wl _) ?_
    filter_upwards [solo, a, b] with i si ai bi j z zi
    exact M.backs_left i _ _ _ si d ai bi zi
  have h := (Rib.braid q _).uncorks_inv.toCoreBeta.seq
    (left.seq (Rib.braid q p).uncorks_hom.toCoreBeta)
  rwa [← Rib.braid_right, Rib.inv_hom_seq] at h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
