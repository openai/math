module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-! # Entry into an expanse -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse

open _root_.CategoryTheory DG Lab

-- Limit defeq costs
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {Y : Mint U.heart}
  [CanvasLaw] (S : U.Expanse Y) (m : Seal.Mode)
  {L : Lab ι} {b : ℕ} (v : U.Valid L b)
  {r : ℝ} (y : Y.Good r)
include v y

theorem ready : S.scene.Ready :=
  fun _ hz => (v.priced y).complete hz

theorem transfer {k} (le : k ≤ m) :
    (U.stage L).At k (S.venue m).P.price (S.restricted m) r (S.enter m L k) ∧
    S.enter m L k ≫ S.see m = U.look Y L k := by
  have h := S.ready v y
  apply v.ready.lift (q := S.scene.house.P.price)
    (fun _ hz => (h.complete m (v.inside hz)).mono le)
    (fun _ hz => k.complete (h (v.inside hz)))
    (fun _ hz => (h.see m).shows (v.inside hz))
  rw [mul_one]
  let x : S.Frame m := (h.comp_see m).some
  exact (v.look k y).of_iso x.restrict.symm

theorem tiny : S.scene.Tiny m := by
  intro J _ f e he
  obtain ⟨z,hz,t⟩ := v.tiny m J f he
  refine ⟨z,v.inside hz,fun j => ?_⟩
  have a := (S.transfer m v y le_rfl).1
  let i := Graph.Rep.isoAt a.gen.some (f j)
  exact ⟨((S.venue m).P.price z).high_iso ((a.shows hz).high_iff.mpr (t j).1) i,
    ((S.venue m).P.price z).low_iso ((a.shows hz).low_iff.mpr (t j).2) i⟩

theorem bench : (S.venue m).P.Bench b :=
  (v.priced y).bench.pull (fun hz => (S.ready v y).display m hz) (fun _ => rfl)

theorem seePassport :
    (S.venue m).Passport S.scene.house (.id ι) 1 (S.see m) := by
  have : Finite ι := v.rich.finite
  have a := S.bench m v y
  have d := (v.priced y).bench
  exact .extend a d (Route.enters_id _).toSafe
    (fun _ hz => (((S.ready v y).see m).shows hz).quotes a d hz hz)

theorem enterPassport {k} (le : k ≤ m) :
    ((U.stage L).sec k).Passport (S.venue m) (.id ι) r (S.enter m L k) := by
  have : Finite ι := v.rich.finite
  have e : (Route.id ι).Enters L U.test.cone := .of_maps fun _ hz => v.inside hz
  have a := v.bench k
  have d := S.bench m v y
  exact .extend a d e.toSafe
    (fun _ hz => ((S.transfer m v y le).1.shows hz).quotes a d hz (v.inside hz))


theorem earned : S.Earned m L b r := by
  have h := S.ready v y
  have u := S.tiny m v y
  refine ⟨h,h.spec m,u,S.bench m v y,S.seePassport m v y,
    u.faithful (h.see m).runs,h.comp_see m,
    fun _ le => (S.transfer m v y le).1.gen,
    fun _ le => S.enterPassport m v y le,
    fun _ le => (S.transfer m v y le).2,
    fun k => (v.look k y).gen,?_⟩
  intro k le x w t
  have a := (v.look k y).runs
  obtain ⟨i,e⟩ := v.ready.isoH₂ (p := S.scene.house.P.price)
    (fun _ hz => k.complete (h (v.inside hz)))
    (F := S.enter m L k) (K := S.see m) (r := r)
    (by rw [(S.transfer m v y le).2]; exact a)
    a ((Graph.Rep.isoPost w (S.see m).h ≪≫ x.restrict) ≪≫ t.symm)
  refine ⟨i,fun j => ?_⟩
  exact (Graph.Rep.isoAt t j).eq_comp_inv.mp (e j)

end OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse
