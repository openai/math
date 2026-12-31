module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight.Recoil

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


variable {g : Chord B τ A σ}
    {p : Freight b d f} {q : Freight d b g}

lemma meter_recoil {X Y Z} {x : b.shelf.Active X} {y : d.shelf.Active Y} {z : b.shelf.Active Z}
    (i : Freighter f x y) (j : Freighter g y z) (k : Freighter (.refl ..) x z)
    (e : j.map.comp i.map = k.map) (m) :
    i.meter (j.meter m) = k.meter m := by
  refine Meter.ext_eval fun s => congrArg m.eval ?_
  have a := j.good.deskHom_comp i.good (d.quote _ y).healthy (b.quote _ z).healthy
  have eq : k.hom = j.hom.comp i.hom := by
    rcases k with ⟨_,_⟩
    cases e
    exact a
  rw [eq,Desk.Hom.script_comp]

lemma Freight.Carries.reverse {u v} (h : p.Carries u v) (st : u ∈ b.stable)
    (r : q.Recoil p) (pg : p.Good) (sb : b.Scaffold) :
    q.Carries v u := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  have stable : (localRoute b).Settles s s := Carries.settles st
  let := sb.ample
  obtain ⟨X,x,g,d⟩ := (sb.active.and (h.and stable)).exists
  apply Settles.carries
  filter_upwards [pg.launch x,g] with Y e f
  filter_upwards [sb.reserved x,d] with Z a b y z j hj m
  obtain ⟨i,hi⟩ := e y
  obtain ⟨k,hk⟩ := a z
  erw [b k hk m, f i hi _, meter_recoil i j k (r i j hi hj k hk)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
