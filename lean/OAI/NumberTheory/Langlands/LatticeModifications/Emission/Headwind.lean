module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Inspect
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Crossing relays through a change of laboratory
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Lab

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {ι : Type} {L : Lab ι} {m : Seal.Mode}
variable {x : Lot K I} {y : Lot K J}
variable {A : Screen x e L} {B : Screen y e L}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {K' : Ac.{0}} [Tensor K'] {I' J' : Type}
variable {D' : Type} [AddCommGroup D'] {e' : D' → Prop}
variable {x' : Lot K' I'} {y' : Lot K' J'}
variable {b' : x'.U.Branch y'.U} {P' : Projector x' y' b'}

omit [Serre.Available] in
theorem Screen.Detects.cross {κ : Type} {M : Lab κ} {B : M.Venue} {p : Route ι κ}
    (d : A.Detects m)
    (chairs : B.Seated m)
    {d₁ d₂} (a : (A.sec m).P.Bench d₁) (b : B.P.Bench d₂)
    (hp : B.P.Admits L p)
    {r s} {f g : (A.sec m).C ⟶ B.C}
    (t : (A.sec m).Passport B p r f) (u : (A.sec m).Passport B p s g)
    (i : (A.key m).post f.h ≅ (A.key m).post g.h) :
    f = g := by
  let V : L.Venue := ⟨B.C,B.newPrice p,0⟩
  exact d.unique (V := V) (fun _ hz => chairs (hp.spec hz).mem)
    (fun _ => t.shows_new a b hp) (fun _ => u.shows_new a b hp) i

theorem Projector.Emits.passport [Finite ι]
    {f r} (h : P.Emits m A B r f)
    {d₁ d₂} (a : (A.sec m).P.Bench d₁) (b : (B.sec m).P.Bench d₂) :
    (A.sec m).Passport (B.sec m) (.id _) r f :=
  .of_shows a b (Route.enters_id _) h.shows

variable {κ : Type} {M : Lab κ} {A' : Screen x' e' M} {B' : Screen y' e' M}
variable {g : Graph.Map (x.core.seeds e) (x'.core.seeds e')}
    {g' : Graph.Map (y.core.seeds e) (y'.core.seeds e')}
    {F : (A.sec m).C ⟶ (A'.sec m).C} {G : (B.sec m).C ⟶ (B'.sec m).C}

theorem Projector.Emits.square [Finite ι] [Finite κ]
    {r r' f f'} (h : P.Emits m A B r f) (h' : P'.Emits m A' B' r' f')
    (d : A.Detects m) (chairs : (B'.sec m).Seated m)
    {d₁ d₂ d₃ d₄}
    (a : (A.sec m).P.Bench d₁) (b : (B.sec m).P.Bench d₂)
    (a' : (A'.sec m).P.Bench d₃) (b' : (B'.sec m).P.Bench d₄)
    {p : Route ι κ} (hp : (B'.sec m).P.Admits L p) {s t}
    (u : (A.sec m).Passport (A'.sec m) p s F)
    (v : (B.sec m).Passport (B'.sec m) p t G)
    (meld : ((h.admits.signal e).push g').Meld ((h'.admits.signal e').pull g))
    (i : (A.key m).post F.h ≅ (A'.key m).pre g)
    (j : (B.key m).post G.h ≅ (B'.key m).pre g') :
    CommSq F f f' G := by
  exact ⟨d.cross chairs a b' hp (u.comp (h'.passport a' b')) ((h.passport a b).comp v)
    (inspectSquare h.carries.some h'.carries.some meld i j).symm⟩

omit [Serre.Available] in
theorem Lot.take_box (u : Graph.Map x.core.graph x'.core.graph)
    (v : Graph.Map x.grove.graph x'.grove.graph)
    (h : x.includeGraph.comp v = u.comp x'.includeGraph)
    (yaw : Graph.Map (relief e) (relief e')) :
    (x.take e).comp (v.box yaw) = (u.box yaw).comp (x'.take e') := by
  rw [Lot.take,Lot.take,Graph.Map.box_comp,Graph.Map.box_comp,h]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
