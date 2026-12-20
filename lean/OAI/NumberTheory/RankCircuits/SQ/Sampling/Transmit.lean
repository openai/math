module

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Walk
public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Interp
public import OAI.NumberTheory.RankCircuits.SQ.Correction.Wheel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open NSA Growth HX HX.Obj
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {X : C.Obj}

namespace Panel

open Correction
namespace Screen
variable {p : Panel} {ρ : p.hue → (X ⟶ₕ X)} (h : p.Screen ρ)

def turn (e : p.Walk (steps G)) : X.Aut := ⟨ρ (p.paint (steps G) e), h.bijective (p.paint_unit _ _)⟩

theorem legal_turn : Legal h.turn := by
  legal_intro I x hx
  exact (h.legal I).app (show Plot (fun i => p.paint _ (x i)) from by legal)

theorem single (i) : (h.turn (p.single _ i)).hom = ρ (p.color i) := by
  simp [turn,p.paint_single]

theorem shiftable (i) : Shiftable h.turn (p.single _ i) := by
  let n := steps G
  obtain ⟨f,b,e⟩ := p.march n i
  let v (x : p.Walk n) := G.res (hval (x i))
  have small (x : p.Walk n) : G.Mod (hval (x i)) := by
    have r : 0 ≤ (hval (x i) : ℝˢ) ∧ (hval (x i) : ℝˢ) < (n : ℝˢ)+2 := by
      standardize; push_cast; constructor; positivity; exact_mod_cast (x i).isLt
    have := steps_range G
    change G.v^2 ≤ n ∧ (n : ℝˢ) ≤ G.v^2+2 at this
    trop only [r,this]
  refine ⟨f,v,by legal,b,Scale.legal_res_of_mod (by legal) small,fun x => ?_⟩
  rcases e x with ⟨t,a⟩ | ⟨a,b'⟩
  · left
    constructor
    · apply Iso.hom_injective
      change ρ (p.paint n (f x)) = (h.turn _).hom.comp _
      rw [single,t,h.mul]
      rfl
    · unfold v; rw [a]; push_cast; rtrop only [small x]
  · right
    unfold v; rw [a,b']; push_cast
    have : G.v^2 ≤ n ∧ (n : ℝˢ) ≤ G.v^2 + 2 := steps_range G
    rw [Scale.res_zero,zero_add, ← Scale.res_pow (by trop)]
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    rw [Scale.res_le_iff (by trop) (by trop only [this])]
    trop only [this]

theorem transmit [G.Pocket] (v : p.vivid) (etch : p.Etched)
    {s : Scale} (sg : s ≤ G) (sd : s.Mod p.d) (M : X.Sub)
    (low : ∀ e, Shiftable h.turn e → s.Tiny (((h.turn e).hom.image M).leak M))
    (x) : s.Tiny (((ρ x).image M).leak M) := by
  refine h.spread_tiny etch v sg sd M (fun i => ?_) x
  have t := low _ (h.shiftable i)
  rw [single] at t
  exact t

end Screen

theorem etched (p : Panel)
    (clean : ∀ a : ℕˢ, 0 < a → a < p.m → p.unit (p.nat a)) : p.Etched := by
  unfold Etched
  standardize with clean
  intro i j h
  rcases lt_or_gt_of_ne h with l|l
  · rw [← neg_sub]
    exact IsUnit.neg (by
      rw [← Nat.cast_sub (show i.val ≤ j.val from l.le)]
      exact clean _ (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans_lt j.isLt))
  · rw [← Nat.cast_sub (show j.val ≤ i.val from l.le)]
    exact clean _ (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans_lt i.isLt)
end Panel

end OAI.NumberTheory.RankCircuits.SQ.Sampling
