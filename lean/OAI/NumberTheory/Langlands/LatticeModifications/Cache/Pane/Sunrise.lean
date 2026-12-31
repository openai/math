module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Morning
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Chime
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Flick

/-! Day at station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

omit [Serre.Available] in
private theorem slot {C : Type} [SmallCategory C] {x y z u v w : C}
    (i : x ≅ z) (j : u ≅ w) {a : y ≅ z} {b : v ≅ w} {f g}
    (m : f ≫ b.hom = a.hom ≫ g) :
    ((i ≪≫ a.symm).hom ≫ f ≫ (j ≪≫ b.symm).inv) ≫ j.hom = i.hom ≫ g := by simp [m]

variable (w : Weather t)
include w

private theorem relay (D : Gleaner x U m) (d : D.Good 1) : Relay t D :=
  have A := (w.glass d).some
  { junction := w.spool.junction A.toAlbum
    cash i j q := cash (A.richY i q.2) (A.richY j q.2)
    move := w.spool.move
    pass i j u k := passFat A.gy (A.fatY i) (A.fatY j) u (A.hoty.mono fun _ h => k ⟨_,h⟩)
    faith i j u v k := faith A.gy (A.fatY i) (A.fatY j) u v (A.hoty.mono fun _ h => k ⟨_,h⟩)
    quiet i j := quietFat A.gy (A.fatY i) (A.fatY j)
    quietSeen i j q := quietRich (A.richY i q.2) (A.richY j q.2)
    detect y k := darkScan A.gy y (A.hoty.mono fun _ h => k ⟨_,h⟩) }

variable [Fanfare.TuningLaw]

private theorem port {q : Tint t} {r : h.seed → Row M h.X.Obj} (l : ∀ v, LX q v (r v)) : Nonempty (Port l) := by
  obtain ⟨_,_,k⟩ := w.perch
  obtain ⟨b,add,⟨c⟩⟩ := Fanfare.TuningLaw.tuned (t := t) k (fun v => (l v).here)
  refine ⟨⟨b,add,fun v => (l v).iso ≪≫ (c.iso v).symm,?_⟩⟩

  intro v z e
  obtain ⟨_,a,m⟩ := c.move e
  refine ⟨_,a,?_⟩
  exact slot _ _ m

private theorem gate : Tollgate t := by
  obtain ⟨D,d⟩ := w.clear.existsLight
  obtain ⟨A⟩ := w.glass d.mint
  exact {
    ext i j := A.gx.row_ext (A.fatX i) (A.fatX j).warm.2
    pass {_ v z _ _ i j _ u} m := passFat A.gx (A.fatX i) (A.fatX j) u
      (((A.hotx v).and (A.hotx z)).mono fun _ h => w.spool.seen A.toAlbum m h.1 h.2)
    quiet l v z := quietFat A.gx (A.fatX (l v)) (A.fatX (l z))
    src := port w
  }

theorem sunrise [MoritaLaw] (r : t.Rented) : Day t :=
  morning w.clear r (gate w) (relay w)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
