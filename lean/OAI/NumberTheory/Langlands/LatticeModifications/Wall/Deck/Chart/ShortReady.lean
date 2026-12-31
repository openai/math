module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.OnShort.Short
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.BackdropBasic

/-! # Short arcs are ready -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart

open AlgebraicGeometry.Langlands
open Filter Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
variable (j : Y.Chart b) (ct : Y.Activation r C)
variable [ReadingAPI] [MotionAPI]

theorem short_ready :
    j.OnShort ct fun {_ δ} a => b.backdrop.Ready a.Γ a.sub δ := by
  intro w hw
  refine ⟨_,Finset.Subset.refl T,hw,fun U hs _ => ?_⟩
  refine (eventually_mem_nhdsWithin).mono fun δ hp => ?_
  obtain ⟨e,hp,ready⟩ := b.backdrop.short_ready F (δ := δ) hp
  exact ⟨e,hp,fun _ _ bd => ready _ _ fun i h => bd i (hs h)⟩

theorem short_harbor [HarborAPI] {p : ℝ} (hp : 0 < p) :
    j.OnShort ct fun a => ∃ N, a.path.Harbor p N := by
  apply (j.short_ready ct).mp
  intro w hw
  obtain ⟨m,hb⟩ := b.backdrop.exists_bounded
  obtain ⟨V,s,n,c,hc,h⟩ := b.backdrop.ready_harbor F hb w hw
  refine ⟨V,s,n,fun U hs _ => Eventually.of_forall fun _ =>
    ⟨p/c,div_pos hp hc,fun a _ bd r => ?_⟩⟩
  have l := h hs a.Γ (div_pos hp hc).le (fun i hi => bd i (hs hi)) r a.follows
  rw [mul_div_cancel₀ _ hc.ne'] at l
  exact ⟨_,l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart
