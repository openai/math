module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.View
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Shimmer
import OAI.NumberTheory.Langlands.Cube.LayerEff
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.DG.EffTri

/-!
# Transporting positivity and cube rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

open cpx

variable [Serre.Available.{0}] {n : ℕ}

section
variable {X : Vtx n ⥤ S.Packet}

omit [Serre.Available] in
lemma represents_strict :
    RepresentsL (X ⋙ S.inclusion.f)
      (fun _ _ e => S.book.rep (X.map (Cube.hom e))) :=
  fun _ _ _ => ⟨goL.mp (S.book.go_rep _),rfl⟩

private abbrev displayed (X : Vtx n ⥤ S.Packet) :=
  displayL (X ⋙ S.inclusion.f) (fun _ _ e => S.book.rep (X.map (Cube.hom e)))

private lemma strict_iff {u D} (h : S.Proper u D) (d : ∀ i, D (X.obj i)) :
    S.reader.Exact ((displayed X).wl u) ↔ Acyclic (tot (h.reading.diagram X d)) := by
  rw [acyclic_tot_iff]; rfl

theorem positive_via [FoilLaw] (a : S.Torch) :
    S.Positive X ↔ S.PositiveL (X ⋙ S.inclusion.f) := by
  constructor
  · intro p
    refine represents_strict.positive (a.up ?_)
    intro m u _ v g
    let h : S.Proper u (fun t => Glint S.s m (u * t.val)) :=
      proper (fun _ => a.check.bright)
    exact (strict_iff h g).mpr (p h v g g)
  intro p _ _ _ _ h v g d
  apply (strict_iff h d).mp
  exact PositiveL.display p a.bright represents_strict v (fun i => (g i).relax)

end

variable {X : Vtx n ⥤ S.PacketL}

theorem PositiveL.of_faces {X : Vtx (n+1) ⥤ S.PacketL} (i : Fin (n+1))
    (p : ∀ b, S.PositiveL (faceF i b ⋙ X)) : S.PositiveL X := by
  intro m u _ v g D h d
  have f b : Acyclic (tot (faceF i b ⋙ (view u D h).diagram X d)) :=
    p b v (fun _ => g _) D h (fun _ => d _)
  obtain ⟨_,t⟩ := Cube.tri i ((view u D h).diagram X d)
  exact thick_acyclic.right ⟨_,_,t⟩ (f false) (f true)

theorem PositiveL.translate (p : S.PositiveL X) (b : S.BrightL)
    {q} (k : ∀ i, Compatible q (X.obj i)) : S.PositiveL (acted X k) := by
  let f := fun i j e => S.bookL.rep (X.map (Cube.hom (e : i ≤ j)))
  have r : RepresentsL X f := fun _ _ _ => ⟨S.bookL.go_rep _,S.bookL.arrow_rep _⟩
  have w : S.MarkedPositive ((displayL X f).wl q.val) :=
    MarkedPositive.wl (PositiveL.display p b r) b (boundL q).toBroadL
  intro _ _ _ v
  exact RepresentsL.positive (X := acted X k) (f := fun i j e => (f i j e).wl q.val.box)
    (fun _ _ _ => ⟨.wl (X.obj _).ok (X.obj _).ok q.ok (S.bookL.go_rep _),rfl⟩) w v

lemma beam_positive {p q : S.PacketL} {f : p ⟶ q}
    (h : ∀ {m u r}, HasMass S.s m u.box r →
      GlintL S.s m (u * p.val) → GlintL S.s m (u * q.val) → IsIso (seeL u f)) :
    S.PositiveL (Taut.beam f) :=
  fun v g _ _ _ => Taut.acyclic _ (h v (g ⊥) (g ⊤))

lemma Sheen.positiveL {p : S.PacketL} {a : Sheen M p.val.box}
    (h : Shiny S a) (b : S.BrightL) :
    S.PositiveL (Taut.beam (S.bookL.arrow p p a.mx)) := by
  refine beam_positive (fun {m u _} _ g _ => ?_)
  rw [seeL_arrow _ (goL.mp (go le_rfl (uses h))), ← prefixing_mx]
  exact (h.prefixing u.box).see (b g)

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
