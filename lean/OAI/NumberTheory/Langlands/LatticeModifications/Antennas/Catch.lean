module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing

/-! # Identity shots are caught as identities -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Emission Shuttle Filter
open scoped Ac

private lemma regrade_id {B : Bench} {H : Heart} (e : B.Eye H)
    (R : Graded B.N Grade) (x : B.N) {g : Grade} (z : 0 = g) :
    Car.mk (e.map ((Car.pure R B.A (aid (B.F x))).regrade z).arr) =
    (Car.pure R e.active (aid (e.eval x))).regrade z := by
  subst g
  change e.map (aid _ ≫ₐ B.F.map (R.eta x).hom) =
    aid _ ≫ₐ e.eval.map (R.eta x).hom
  simp

section

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

lemma catchYear_id (x : Grain M.N) (i) :
    catchYear v (Shoot.id M x) i = Ent.id .. :=
  regrade_id (v.lamp i).eye _ _ _

lemma catch_id (a : Raw H v) (h : H.Legal (Shoot.id M a.grain)) :
    catchEdge a a ⟨_,h⟩ = 𝟙 _ := by
  apply Yard.year_ext
  filter_upwards [yearCatch (a := a) (b := a) (H := H) ⟨_,h⟩, Yard.year_id a] with i f g
  rw [f,g]
  exact catchYear_id _ _

lemma reads_id {D : DGCat.{0}} {x : H.grove.graph.Rep D.Obj} {j}
    (w : ReadsRaw (v := v) x j)
    (a : H.grove.V) (h : H.Legal (Shoot.id M a.val)) :
    x.map (i := a) (j := a) ⟨_,h⟩ = 𝟙 _ := by
  obtain ⟨i⟩ := w
  rw [← cancel_epi (i.hom.app a), ← i.hom.naturality]
  change (cpx.ι _ ⋙ j.h).map (catchEdge _ _ ⟨_,h⟩) ≫ _ = _
  erw [catch_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end

open Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}

variable (x U F m) in
lemma id_legal (a) : (x.garden U F m).Legal (Shoot.id _ a) :=
  Hedge.legal_id (.of_forall fun _ => Guard.coherent_any) a

variable (x U F m) in
abbrev rest (v : (net x U F m).Obj) : (net x U F m).edge v v :=
  ⟨_,id_legal x U F m _⟩

variable (x U F m) in
def Quiet : Prop :=
  ∀ v, (pos x U F m).map (rest x U F m v) = 𝟙 _

lemma quiet {s} (h : x.Gift U F m s) : Quiet x U F m :=
  fun v => reads_id h.read v _

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
