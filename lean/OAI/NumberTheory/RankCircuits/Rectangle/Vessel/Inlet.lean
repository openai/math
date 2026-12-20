/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Fill
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Tide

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
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

lemma floodArc {s : Slot} {L : z.soil p} {Y : z.Stage} {f : z.Vy x p ⟶ₕ Y.obj}
    (hx : z.Width x)
    (model : Model Y (z.stroke 6 ◃ L) (z.stroke 2 ◃ L))
    (sign : Paints (z.stageY p x) Y f (z.stroke 6 ◃ L) 1)
    (earth : z.earth ≤ L)
    (gen : L ≤ z.stroke 4 ◃ L ⊔ z.earth)
    (off : ∀ c : z.Cell p, ¬ c.Lit s → ∀ u : z.yarn c, u ∈ₗ z.stroke 6 ◃ L)
    (extra : ∀ y j, z.Width y → z.Digits p j y → z.G.res x < z.G.res y →
      ∃ h, 0 < h ∧ ∃ d, z.Plays d h ∧ z.ballast j ◃ L ≤ z.gust d ◃ L) :
    (f.comp (z.lunar p x s.a s.b)).Surjective := by
  have hp := model.hp
  have top : z.stock ≤ z.stroke 2 ◃ L := sup_le model.high (Wind.mono _ earth)
  have cov : z.stroke 6 ◃ L ⊔ z.stock = z.stroke 2 ◃ L := by
    refine le_antisymm (sup_le model.le top) ((Wind.mono _ gen).trans ?_)
    rw [Wind.sup,stroke_two_four]
    exact sup_le_sup le_rfl le_sup_right
  have den : z.tailstock ≤ z.stroke 6 ◃ L := by
    refine sup_le model.low ?_
    rw [stroke_two_four]; exact Wind.mono _ earth
  apply z.tide hp hx
  intro y hy lt
  have mk : CanDraw _ _ _ _ _ _ 1 :=
    ⟨z.master_fitsY hp hy.strip,model,Rod.sends_one.mpr den,Rod.sends_one.mpr top⟩
  refine ⟨mk.draw,?_,?_⟩
  · have l : x ≤ₐ[z.G.v] y := by rtrop
    exact (mk.paints.comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l))) mk.low).eq_same sign model.fits
      (by rw [one_mul,nib_one])
  let j := z.step p y
  have m : z.Digits p j y := z.step_digits hp hy.strip
  obtain ⟨h,pos,d,u,k⟩ := extra y j hy m lt
  have low : z.rim j ≤ z.stroke 6 ◃ L ⊔ z.gust d ◃ z.stroke 2 ◃ L := by
    refine sup_le (model.low.trans le_sup_left) ?_
    rw [wall,Wind.sup,stroke_two_four,Wind.swap (z.gust d)]
    exact sup_le ((Wind.mono _ ((Wind.mono _ earth).trans k)).trans le_sup_right)
      ((Wind.mono _ earth).trans le_sup_left)
  refine flood (z.model_stageY m) model pos u low cov ?_
  have act := (mk.paints.mono le_sup_left).comp (z.sign_lunar m s.a s.b) (Rod.sends_one.mpr low)
  rw [one_mul] at act
  refine act.congr mk.source ?_
  intro c v _
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [Rod.sub_hit,Rod.one_hit,bow,z.prune_on hc,sub_self]; simp
  · exact (off c (Cell.fog_lit.not.mp hc) _).mono le_sup_left

end Boat
end OAI.NumberTheory.RankCircuits.Square
