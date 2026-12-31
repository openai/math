module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reads
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Permit.Tie
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest

import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Cubes acyclic wherever read.
-/

open Program cpx

lemma ac_zero {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {n} {X : Vtx n ⥤ C} (z : ∀ v, IsZero (X.obj v)) : Acyclic (tot X) :=
  fun _ => eff_iff.mpr fun _ _ _ => ⟨_,𝟙 _,inferInstance,fun _ => 0,
    fun _ _ => rfl,fun i => (z i).eq_of_tgt ..⟩

lemma bare {p : e.Packet} (a : ¬ Aboard p) : 𝟙 p = 0 :=
  e.program.arrow_zero _ _ (.zero ((Ultrafilter.eventually_not.mpr a).mono
    fun _ k _ => Mat.ext fun j => (k ⟨j⟩).elim))

namespace Permit

variable {h : Heading D ι} {t : Stamp M} {r : Reader M D}
    (w : Permit e h t r) {n : ℕ} {F G : Vtx n ⥤ e.Packet} {p : e.Packet}

lemma faint (x : Moor e t) (p : FullDom (x.dom h)) (z : ¬ Aboard p.val) :
    IsZero ((w.eval x).obj p) := by
  rw [IsZero.iff_id_eq_zero,← (w.eval x).map_id,
    show 𝟙 p = 0 from bare z,Functor.map_zero]

def Clears (F : Vtx n ⥤ e.Packet) :=
  ∀ (x : Moor e t) (d : ∀ v, x.dom h (F.obj v)), Acyclic (tot (w.see x F d))


lemma clears_iff {X : Board M D n} (g : e.program.Runs X) :
    w.Clears g.cube ↔ Course.Checks e h t r X := by
  refine ⟨fun k x s m d a => ?_,fun k x d => ?_⟩
  · let y : Moor e t := ⟨x,m,s⟩
    exact (page_runs (w.proper y) g _).mpr (k y (fun v => ⟨d v,a v⟩))
  · exact (page_runs (w.proper x) g d).mp (k _ x.at_stamp x.ok
      (fun v => (d v).1) (fun v => (d v).2))

variable {w}

lemma Clears.iso (k : w.Clears F) (u : F ≅ G)
    (s : ∀ x : Moor e t, ∀ v, x.dom h (G.obj v) → x.dom h (F.obj v)) : w.Clears G :=
  fun x d => Test.Reading.acyclic_tot_iso (w.seeIso x _ d u) (k x (fun v => s x v (d v)))

lemma Clears.acted (k : w.Clears F) (d : ∀ v, Compatible p (F.obj v)) :
    w.Clears (acted F d) := by
  intro x f
  by_cases z : ∃ v, Aboard (pair (d v))
  · obtain ⟨v,z⟩ := z
    obtain ⟨a,b⟩ := aboard_pair.mp z
    have u : x.has p := (f v).1.mono (b.inLeft (d v))
    have l i := x.dom_add u (d i) ((f i).1.mono (a.inRight (d i))) (f i)
    exact Test.Reading.acyclic_tot_iso (w.tie x u F d l f).some (k _ l)
  · exact ac_zero fun v => w.faint x _ (not_exists.mp z v)


lemma Clears.wl {X : Board M D n} (g : e.program.Runs X) (k : w.Clears g.cube)
    {p} (u : e.program.ok p) (g' : e.program.Runs (X.wl p)) : w.Clears g'.cube := by
  let d : ∀ v, Compatible ⟨p,u⟩ (g.cube.obj v) := g'.ok
  rw [g.cube_wl d]
  exact k.acted d

end Permit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
