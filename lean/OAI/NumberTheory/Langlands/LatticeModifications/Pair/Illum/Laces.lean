module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay
public import OAI.NumberTheory.Langlands.BUP.Lenient

/-! # Annual songs on clips -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
/-- A one-point station with arrow soup `X`. -/
abbrev gum (X : Type) : Graph := ⟨Unit,fun _ _ => X⟩

abbrev onGum {C : Type} [Category C] {X : Type}
    (c : C) (f : X → (c ⟶ c)) : (gum X).Rep C :=
  ⟨fun _ => c,f⟩

def gum_leg {G H : Graph} (d : G.Dap H) {C : DGCat.{0}} [Stable C]
    (y : H.Rep C.Obj) {X : Type} (v : G.Obj)
    (p : X → G.edge v v) (a : d.ok v) (h : ∀ s, d.has (p s)) :
    (d.fill y).pre (H := gum X) ⟨fun _ => v, p⟩ ≅
      onGum (y.obj (d.obj v a)) (fun s => y.map (d.map (p s) (h s) a a)) :=
  Graph.Rep.isoMk (fun _ => d.iso y v a) (fun e => d.nat y (p e) (h e) a a)

namespace Relay
variable (r : Relay f U)

abbrev Script (_ : Relay f U) := f.Song (Sigma fun _ : I => I)
abbrev stations := r.clips.grove.seeds r.F.plainHead.eff
abbrev rootclip : r.clips.Clip :=
  ⟨1,r.right.empty,fun _ => 0,.of_forall fun _ => r.home.empty⟩
abbrev mark : r.stations.Obj := (r.rootclip,0)

def pluck (s : r.Script) : r.stations.edge r.mark r.mark :=
  @Graph.BoxEdge.horizontal r.clips.grove.graph _ r.rootclip r.rootclip
    ⟨Shoot.fromWire _ _ _ rfl (fun i => f.tune (s i) _),
      Hedge.Open.fromWire (H := r.right.fol.hedge) rfl rfl
        (.of_forall fun i => f.tuned (s i) _)⟩ _

lemma listens (i) : (r.lifted i).ok r.mark := r.home.empty

lemma upright (s : r.Script) (i) :
    (r.lifted i).has (r.pluck s) :=
  Hedge.Open.fromWire (H := r.home.fol.hedge) rfl rfl
    (.of_forall fun j => f.tuned (s ⟨i,j⟩) _)

abbrev flatScore : (gum r.Script).Rep r.right.venue.C.Obj :=
  onGum r.right.seed r.right.song
abbrev score (i : I) : (gum r.Script).Rep r.home.venue.C.Obj :=
  onGum r.home.seed (fun s => r.home.song (fun j => s ⟨i,j⟩))

lemma issued [BareLaw] :
    r.cat.bup.Issues r.score (r.flatScore.post r.exit.h) := by
  have x := r.emulates.issues.pre (H := gum r.Script) ⟨fun _ => r.mark,r.pluck⟩
  exact x.iso
    (fun i => ⟨gum_leg _ _ _ _ (r.listens i) (fun s => r.upright s i)⟩) ⟨Iso.refl _⟩

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
