module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.OarPrice
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sheet

/-!
# Static variant of fleet packing

We use the same proof, taking a shape with a single vertex. A packed
nick, a pre-quotient comparison and, through each inlet, a regatta.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open DG _root_.CategoryTheory Filter BUP

set_option autoImplicit false


variable {M : Type}
variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
    [∀ i, Stable (C i)] [∀ i, Stable (D i)] {K : BUP U C} {L : BUP U D}

set_option backward.isDefEq.lazyProjDelta false

section

variable {A B A' B' : DGCat.{0}}

-- As for the cuts of ArithmeticShtukas.Mountain.Salon
lemma port_square {J : Shape}
    {x : Nick M A (J ⤇ B)} {y : Nick M A' (J ⤇ B')}
    {f : A ⟶ A'} {g : B ⟶ B'}
    (h : x.Square y f (g.diag J)) (v : J.Obj) :
    (port x v).Square (port y v) f g := by
  unfold port Nick.Square
  rw [Nick.pre_post,← Nick.post_comp]
  let e : g.rep.comp (vert B v).enh ≅
      (vert B' v).enh.comp (g.diag J).rep :=
    DMap.isoOfEq (by rw [DMap.mk_comp,DMap.mk_comp,DMap.mk_rep,DMap.mk_rep]
                     exact (DMap.diag_vert g v).symm)
  exact ⟨x.postChange e ≪≫ eqToIso (x.post_comp ..) ≪≫ Nick.postIso h.some _⟩

lemma Tolled.iso [Stable A] [Stable B] {P Q c} {x y : Nick M A B}
    (h : Tolled P Q c x) (e : x ≅ y) :
    Tolled P Q c y := by
  constructor <;> dsimp only
  · rw [← DMap.mk_eq.mpr ⟨Row.srcIso e⟩]; exact h.1
  · rw [← DMap.mk_eq.mpr ⟨Row.tgtIso e⟩]; exact h.2

end

structure Dock where
  shape : Shape
  j : shape.Obj
  unique : ∀ i, i = j
  lift : ∀ A : DGCat.{0}, Strict A (shape ⤇ A)
  eq : ∀ A, (vert A j).comp (lift A) = Strict.id A

class DockLaw : Prop where
  dock : Nonempty Dock

namespace Dock
variable (s : Dock)

private def board {A B : DGCat.{0}} (x : Nick M A B) :=
  x.post (s.lift B).enh

private lemma unload {A B : DGCat.{0}} (x : Nick M A B) (i) :
    port (board s x) i = x := by
  unfold port board
  rw [← Nick.post_comp,← Strict.comp_enh,s.unique i,s.eq,Strict.id_enh,Nick.post_eta]

end Dock

variable {T : Type} [SmallCategory T]
    {G : Graph} {H : I → Graph} {d : ∀ i, G.Dap (H i)}
    {x : ∀ i, (H i).Rep (C i).Obj} {X : G.Rep K.cat.Obj}

abbrev spot (T : Type) [SmallCategory T] (A : DGCat.{0}) :=
  (Functor.const T).obj (𝟭 A.Obj)

private lemma port_sheet {J : Shape} {A B : DGCat.{0}}
    (x : Nick M A (J ⤇ B)) (g : G.Rep A.Obj) (j) :
    (port x j).sheet g (spot T B) = x.sheet g (Oars.peg T j B) := by
  unfold port
  rw [Nick.sheet_post,Strict.enh_h]
  rfl

private theorem Oars.ports {J : Shape} {a : Nick M K.cat (J ⤇ L.cat)}
    {w : ∀ i, Nick M (C i) (J ⤇ D i)}
    (o : Oars a w) (j : J.Obj) (b : K.Inlet d x X) (l) :
    Nonempty (Regatta d ((port a j).sheet X (spot T _))
      (fun i (_ : True) => (port (w i) j).sheet (x i) (spot T _)) l) := by
  simp only [port_sheet]
  exact Oars.point b o j l

variable {P : BUP.Prices C} {Q : BUP.Prices D}
    (k : K.MatchesNow P) (p : L.MatchesNow Q)

theorem raft [DockLaw] [BUP.Law] [U.CI] {w : ∀ i, Nick M (C i) (D i)}
    {c} (h : ∀ᶠ i in U.f, Tolled (P i) (Q i) c (w i))
    (b : K.Inlet d x X) (l) :
    ∃ (a : Nick M K.cat L.cat) (r : Nick M K.pre L.pre),
      Tolled k.fare p.fare c a ∧
      r.Square a (.mk K.q) (.mk L.q) ∧
      (∀ i, r.Square (w i) (K.eval i).arr (L.eval i).arr) ∧
      Nonempty (Regatta d (a.sheet X (spot T _))
        (fun i (_ : True) => (w i).sheet (x i) (spot T _)) l) := by
  obtain ⟨s⟩ := DockLaw.dock
  have t v : ∀ᶠ i in U.f, Tolled (P i) (Q i) c (port (s.board (w i)) v) := by
    simpa only [s.unload]
  obtain ⟨a,⟨o⟩⟩ := ship k p Ports.id (w := fun i => s.board (w i)) (fun v => ⟨c,t v⟩)
  refine ⟨port a s.j,port o.path s.j,o.tolled k p (t _),port_square o.dry _,?_,?_⟩
  · intro i
    simpa only [s.unload] using port_square (o.wet i) s.j
  · simpa only [s.unload] using o.ports s.j b l

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
