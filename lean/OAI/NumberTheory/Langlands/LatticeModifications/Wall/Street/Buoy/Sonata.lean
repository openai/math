module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy.Reflection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Alignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Station

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {F : FieldOver R.toGround} {D : ℝ}
    {c : S.Center} {C : Scene S F} {t : Tag R.p F.K}

namespace Buoy
variable {r : F.ring} {x : C.Framed} (b : Buoy D r)

variable {O : Layer S} {T : Trait S} {M : Model O T} {u : EStamp M.gd}
    {k : ℕ} {ρ : Radio c M u k} {y : M.space F.ring}
    {L : Setting R} {a : Reading L O} {aim : L.Stone → R.JAll}
    {l : L.Stone} {z : unitBall F.K}

variable (hρ : Aligned ρ a aim)
    (arr : M.Arrived a z x.pilot l y) (target : aim l = 1)
    (hr : u.ideal.val y ≤ Ideal.span {r})
    (white : x.pilot.badge.White)

private lemma dock_part (c : S.Center) (x : C.Framed) :
    b.dock.part c.i x.pilot.data = salt c D x := by
  have e : VertexData.map (R.unjet F.ring) (x.pilot.data c.i) = (x c.i).data :=
    congrFun ((S.fullAtlasEquiv F.ring).apply_symm_apply x.data) c.i
  exact congrArg (VertexData.map (F.ashore D)) e

include hρ arr target white

lemma exit_home :
    ∃ w : Gauge R.n R.E (WittVector R.p R.home),
      Gauge.laurent w = x.pilot.badge.g c.i ∧
      Gauge.trunc k w = ρ.glow (d := b.dock) hr F.red b.red := by
  obtain ⟨g,hg,send⟩ := hρ
  obtain ⟨v,e⟩ := join_pool ρ.medium.cap _
    (Radio.silence (d := b.dock) hr F.red b.red)
  have hv : a.pick x.pilot.badge.inspector l = (scan M u).app v := Subtype.ext <| by
    change O.spIncl.app _ = _
    rw [← Reading.Arrived.pick arr, ← M.map.naturality, ←e]
    exact v.val.prop
  obtain ⟨w,wh,wg⟩ := hg v _ _ white hv
  rw [target, one_smul] at wh
  refine ⟨w,wh,(wg.trans (send _)).trans ?_⟩
  unfold Radio.glow
  congr 1

lemma mirror (ht : ∀ j, C.tag j = t)
    (α : Clip.pegTag T c.peg (M.param.val y) = t.α) :
    c.Mirrors t D x.strings (ρ.through.point (b.probe α hr)) := by
  obtain ⟨w,wh,wg⟩ := b.exit_home hρ arr target hr white
  obtain ⟨p,hp⟩ := ρ.medium.listening (d := b.dock) (b.probe α hr)
  have hp' : p.comp (b.dock.token k).pay = F.sieve t D :=
    by apply b.dock.fund.ext; intro z; exact RingHom.congr_fun hp z
  have hy : Sound M y x.pilot.data := (Reading.Arrived.data arr).symm
  have cl := ρ.medium.clear _ b.dock hr _ hy
  have hs := ρ.spark (d := b.dock) hr p hy
  have e : b.dock.bar (frequency c M y) = F.ashore D t.α := congrArg (F.ashore D) α
  -- replace dependent parameters of spark.
  have cl' := cl
  rw [e, dock_part] at cl'
  have changeSpark {z z' : b.dock.A} {v v' : c.profile.VertexData b.dock.A}
      {h : Cleared c.a z v} {h' : Cleared c.a z' v'} {γ s}
      (spark : Spark h γ p s) (ez : z=z') (ev : v=v') :
      Spark h' γ p s := by subst z' v'; exact spark
  apply b.reflection (p := p) (γ := ρ.glow (d := b.dock) hr) ht cl' white wh wg hp'
    (changeSpark (h' := cl') hs e (b.dock_part ..))
  exact (ρ.decoded_broadcast (d := b.dock) (b.probe α hr) p hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
