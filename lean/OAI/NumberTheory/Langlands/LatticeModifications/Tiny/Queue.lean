module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Opera
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Admitting apertures

Apply the satellite reel into the visibility burst.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}

private theorem flanks {F G H : Face} (i : F ⊆ H)
    (d : Disjoint F.slots G.slots)
    (c : ∀ k ∈ H, k ∈ F ∨ k ∈ G) :
    H.onSlots F.slots = F := by
  ext k
  rw [Face.mem_onSlots]
  exact ⟨fun h => (c k h.1).resolve_right fun n =>
    Finset.disjoint_left.mp d h.2 (Finset.mem_image_of_mem _ n),
    fun h => ⟨i h,Finset.mem_image_of_mem _ h⟩⟩

namespace Opera

variable (o : Opera x y v U w)
include o

theorem admit (a : ℚ) (ha : 0 < a) (hk : 0 < o.k a)
    (burst : Burst x y o.P o.k o.L a) :
    ∃ t : Ticket o, t.a = a := by
  have fin := final_mark o.awards.stock
    (o.ready.nonempty_left.mono o.left.sub) o.sibling.final
  have i : v.wheel.F.onSlots x.F.slots = x.F :=
    flanks o.left.sub o.ready.slots o.ready.fits.saddle.cover
  have j : v.wheel.F.onSlots y.F.slots = y.F :=
    flanks o.right.sub o.ready.slots.symm o.ready.fits.saddle.flip.cover
  have e := mul_pos o.pos ha
  have u : Usage v.wheel.U v.wheel.K y.F (fun _ => Set.univ) w.satellite.w := by
    rw [o.right.uf,o.right.eq_K]
    have g := blur o.ready.satellite.usage
    rwa [Grain.sheet,Grain.box, Batch.use_word] at g

  have g : HasWidth v.wheel.U y.F w.satellite.w (o.sat • step y) := by
    rw [o.right.uf, ← o.clear.pure_y]
    exact o.ready.satellite.approaches
  rw [← j] at u g
  obtain ⟨q,P,vq,m,use,width,eq⟩ := reel o.awards.stock
    (S := x.F.slots) (T := y.F.slots)
    (x := (o.L*a) • step x) (y := (o.L*a) • step y)
    (by rw [i,j]; exact o.ready.slots)
    (by rw [i]; exact o.east e) (by rw [j]; exact o.west e)
    u g fin o.space.slot
  simp only [← o.clear.right] at eq
  have b := burst q vq
  rw [eq,m] at b
  obtain ⟨f,scale,covers⟩ : ∃ f : Flare B v.turret (extraText w P),
      f.Scaled v.wheel.U (fun i => o.k a * v.wheel.unit w.right.mark i) ∧
      f.Covers (o.shades a) (v.wheel.onSlots x.F.slots) w.left.mark (step x) := by
    unfold Flare.Covers Locked Station.unit Scale.unit at b ⊢
    simp only [← o.clear.left, ← o.clear.right] at b
    exact b
  refine ⟨⟨a,P,f,ha,hk,use,?_,?_,?_⟩,rfl⟩
  · rwa [load, sub_smul]
  · unfold Station.unit
    rw [o.space.right]
    exact scale
  · intro c hc A lock
    have l : Locked (v.wheel.onSlots x.F.slots) w.left.mark (c • step x)
        (extraText w P) A := by
      simp only [Locked, Station.onSlots,i,o.left.eq_K,o.left.uf]
      exact lock
    unfold Station.unit
    rw [o.space.left, ← o.left.uf]
    exact covers c hc A l

end Opera

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
