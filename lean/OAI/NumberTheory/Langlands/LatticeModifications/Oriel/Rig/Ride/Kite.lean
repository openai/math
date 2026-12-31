module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Xray
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Filament
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # One-grain lens -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab _root_.Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Cuisine Flight Hold
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Rig.Ride

variable {r : Rig t U F a m b s c z d}
  {E : Ac.{0}} [Abel E] [Measured E]
  (o : r.Ride E)

structure Kite where
  wick : Filament x U F m
  hatch : o.Hatch (xray t a wick.pkt)
  lens : r.Lens (0+o.q) (xray t a wick.pkt)

theorem kite [Service] : Nonempty (Kite o) := by
  obtain ⟨p,l,one,-⟩ := filament r.backed.choose_spec.age (r.k.s.label o.q)
  have h : o.Hatch (xray t a p.pkt) :=
    ⟨p.ok.approaches.supports.extend_pack.symm.trans (congrArg F.extend l),rfl,one⟩
  exact ⟨⟨p,h,h.lens.some⟩⟩

namespace Kite

variable {o} (k : Kite o)

abbrev packet := xray t a k.wick.pkt

abbrev rider : Rider x U m F :=
  ⟨x.scenery.stamp m F, ⟨k.wick.text,k.wick.tag.width,fun _ => tUnit _⟩⟩



lemma ready : k.rider.Ready := by
  have age := r.backed.choose_spec.age
  have one (i) : (k.rider.M.bench i).rank (k.rider.y.aux i) = 1 :=
    (k.rider.y.weight_box i).symm.trans (k.wick.weight_eq i)
  refine ⟨⟨_,_,_,age⟩,⟨rfl,(age.scenery.final age.decks).1⟩,?_,
    tendsto_const_nhds.congr (fun i => (one i).symm)⟩
  let H : Hedge k.rider.M := {k.rider.hedge with roles := x.scenery.rolesTest}
  have g : H.Grown k.rider.y :=
    ⟨k.wick.own, k.wick.ok.approaches.congr (k.wick.ok.width.mono fun _ e => e.symm),
      1,.of_forall fun i => (one i).le⟩
  exact g.parcel ()

abbrev Seed (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  (x.scene U F m).seed.Obj

abbrev seat (w : Seed x U F m) : Grain (x.machine m).N := w.1.val

lemma width (w : Seed x U F m) :
    k.rider.width (seat w) = r.total w o.q := by
  rw [r.total_eq]
  exact congrArg (w.1.val.width + ·) k.hatch.width

lemma ranks (w : Seed x U F m) : ∃ b, Ranks U (seat w) b := by
  have p := w.1.prop.parcel ()
  exact ⟨_, p.tends.congr (fun i => (seat w).weight_box i)⟩

abbrev seed {v} (h : k.rider.Here v) : Seed x U F m :=
  ⟨⟨v,h.1⟩,0⟩


variable {v v' : k.rider.V}
  (h : k.rider.Here v) (h' : k.rider.Here v')
  (f : k.rider.hedge.Arrow v v')

abbrev arrow : (x.scene U F m).seed.edge (k.seed h) (k.seed h') :=
  @Graph.BoxEdge.horizontal (bare x U F m).grove.graph
    (relief (bare x U F m).edict.head.eff) (k.seed h).1 (k.seed h').1 f (0 : Idle)

lemma sunny : Sunny F (r.total (k.seed h) o.q) :=
  k.width _ ▸ h.2

lemma seed_seat (w : Seed x U F m) (p : k.rider.Here (seat w)) :
    k.seed p = w := Prod.ext rfl (Subsingleton.elim ..)

end Kite
end Rig.Ride
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
