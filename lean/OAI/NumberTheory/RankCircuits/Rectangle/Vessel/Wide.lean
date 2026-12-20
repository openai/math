/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Inlet
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma extra_plain {x j} (hx : z.Width x) (m : z.Digits p j x)
    (l : z.G.res (s.t*p.log) < z.G.res x) :
    ∃ h, 0 < h ∧ ∃ d : z.Pulse p, z.Plays d h ∧
      z.ballast j ◃ z.plain s ≤ z.gust d ◃ z.plain s := by
  let a := (x - s.t*p.log) / s.b
  have pos : 0 < z.G.res a := by unfold a; rtrop
  refine ⟨_,pos,z.ballast_le_roll hp hs (by unfold a; trop) pos ?_⟩
  unfold a; rw [div_mul_cancel₀ _ s.b_pos.ne',flag_canon,mul_one]
  trop [m.approx]

variable {x : ℝˢ}

lemma launch_arc (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).comp (z.lunar p x s.a s.b)).Surjective :=
  z.floodArc hx (z.model_hull hp hs z.valid_canon)
    (z.plot_launch hp hs hx.strip).paints (z.earth_plain s) (z.plain_roof (z.ghost_for ..))
    (fun _ hc _ => (z.ghost_all hc _).mono (z.ghost_for ..))
    (fun _ _ hy m _ => z.extra_plain hp hs hy m (by rtrop))

lemma launch_full (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    (z.launch s p x).Surjective := by
  intro _ u; obtain ⟨v,rfl⟩ := z.launch_arc hp hs hx l u; rw [Hom.comp_apply]; exact ⟨_,rfl⟩

lemma launch₂_full (hx : z.Wide x) : (z.launch₂ s p x).Surjective := by
  have m := z.step_digits hp hx.width.strip
  obtain ⟨h,pos,d,u,k⟩ := z.extra_plain hp hs hx.width m (by rtrop)
  have a := z.earth_plain (p := p) s
  have b := z.model_hull₂ hp hs
  exact flood (z.model_stage₂ m) b pos u
    (sup_le (((Wind.mono _ a).trans k).trans le_sup_right)
      ((Wind.mono _ a).trans le_sup_left))
    (le_antisymm (sup_le b.le a) (z.plain_roof (z.ghost_for ..)))
    ((z.plot_launch₂ hp hs hx.width.strip).paints.mono le_sup_left)

end Boat
end OAI.NumberTheory.RankCircuits.Square
