module
public import OAI.NumberTheory.RankCircuits.Crystal.Meander

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet
local notation "G" => Grid J.d

open scoped SumMist

def Frost (σ : ℂ ≃+* ℂ) :=
  ∀ x ∈ J.S, v x ≤ 1 → r.p.Same 16 (σ x) (x^r.q.val)

def spin (_ : Rain J) (σ : ℂ ≃+* ℂ) (t : G) : G :=
  ⟨E.auto σ t, (E.auto_grid _).mpr t.property⟩

def frostPin (σ : ℂ ≃+* ℂ) (a : r.page.Pole) : r.page.Pole where
  val := E.auto σ a.val
  mem := (E.auto_grid _).mpr a.mem
  outer := mt (E.auto_grid _).mp a.outer

variable {r} {σ : ℂ ≃+* ℂ}

lemma Frost.x (h : r.Frost σ) (a : r.page.Pole) :
    (r.sparse a 16).At (r.q.val*2) (fun t => E.T.x (E.auto σ (t.val+a.val))) := by
  have pre : (center a).At 2 (r.page.X a) := (r.peak_X a).mild
  refine ⟨_,pre.pow _, fun t => ?_⟩
  beta_reduce; rw [E.auto_x]
  exact h _ (J.x_mem (E.grid_level _ (r.full_add a t))) (E.xy_int _ (r.dry_add a t)).1

lemma Frost.y (h : r.Frost σ) (a : r.page.Pole) :
    (r.sparse a 16).At (r.q.val*3) (fun t => E.T.y (E.auto σ (t.val+a.val))) := by
  have pre : (center a).At 3 (r.page.Y a) := (r.peak_Y a).mild
  refine ⟨_,pre.pow _, fun t => ?_⟩
  beta_reduce; rw [E.auto_y]
  exact h _ (J.y_mem (E.grid_level _ (r.full_add a t))) (E.xy_int _ (r.dry_add a t)).2

lemma Frost.slide (h : r.Frost σ) (a : r.page.Pole) (g : G) :
    (r.spray a g 16).At r.q.val (fun t =>
      E.T.slope (E.auto σ (t.val+a.val)) (-(E.auto σ ((t+g).val+a.val)))) := by
  have z : r.p.B 0 (E.T.zeta (-g.val)) :=
    r.p.ble.mpr (r.zeta ((grid _).neg_mem (gridL g)))
  have pre : (linear {a,a.shift g}).At 1
      (fun t => E.T.slope (t.val+a.val) (-((t+g).val+a.val))) := by
    have eta : (linear {a,a.shift g}).At 1 (r.page.η a - r.page.η (a.shift g)) := by
      change Mild (1 • _) _
      rw [one_smul]
      exact mild_zeta ..
    refine ((at_c z).sub eta).congr fun t => ?_
    rw [Theta.slope, show (t+g).val = t.val+g.val from rfl,
      show t.val+a.val+ -(t.val+g.val+a.val) = -g.val by abel,
      E.T.zeta_neg (t.val+g.val+a.val),add_assoc]
    simp only [Pi.sub_apply,Sheet.η,Pole.shift_val]
    ring
  rw [←mul_one r.q.val]
  refine ⟨_,pre.pow _, fun t => ?_⟩
  beta_reduce
  rw [← map_neg,E.auto_slope]
  exact h _ (J.slope_mem (E.grid_level _ (r.full_add a t))
    (J.full.neg_mem (E.grid_level _ (r.full_add a (t+g)))))
    (r.p.ble.mp (pre.valid t))

variable {U : ℕ}

def Frost.path (h : r.Frost σ) (s : r.Span U) (a : r.page.Pole) : r.Path U where
  a := a
  A t := E.auto σ (t.val+a.val)
  full t := (E.auto_grid σ).mpr (r.full_add a t)
  outer t := mt (E.auto_grid σ).mp (a.shift t).outer
  orbit g hg :=
    ⟨E.auto σ (-g.val), ⟨(E.auto_grid _).mpr ((grid _).neg_mem g.property),
      by rw [Ne, map_eq_zero_iff _ (E.auto σ).injective, neg_eq_zero];
         exact fun e => hg (Subtype.ext e)⟩,
      fun t => by rw [← map_sub,show (t+g).val = t.val+g.val from rfl]; congr 1; abel⟩
  seen := ⟨(h.x a).inflate (by spade [s]), (h.y a).inflate (by spade [s])⟩
  slope g _ := ((h.slide a g).inflate (by spade [s])).haze (by decide)

lemma Frost.sharp (h : r.Frost σ) :
    (r.soft 1).Fr (r.q.val+r.q.val) (r.page.X (r.frostPin σ r.pin) ∘ r.spin σ) := by
  rw [← mul_two]
  exact (((h.x r.pin).haze (by decide : 1 ≤ 16)).fr.pull center_pull_crystal.soft).congr
    fun t => by
      change _ = E.T.x (E.auto σ _)
      rw [map_add]
      rfl

/-- Crystalline pullback along the Frobenius automorphism on the grid.
Works to depth n (uniform lift convenience). -/
theorem Frost.effect (h : r.Frost σ) (s : r.Span U) {n : ℕ} (hn : n ≤ U^2) :
    Effect r.pin (r.spin σ) n r.q.val (U^60) := by
  obtain ⟨z,hz⟩ := (E.auto σ).surjective (-r.beacon)
  have gz : z ∈ grid J.d := (E.auto_grid σ).mp (by
    rw [hz]; exact (grid _).neg_mem r.beacon_star.1)
  obtain ⟨R,k⟩ := spring (h.path s (r.pin.shift ⟨z,gz⟩)) s
  have e (t) : R.A t + r.beacon =
      (r.spin σ t).val + (r.frostPin σ r.pin).val := by
    rw [k]
    change E.auto σ (t.val+(z+r.pin.val)) + r.beacon = E.auto σ t.val + E.auto σ r.pin.val
    rw [map_add,map_add,hz]
    abel
  obtain ⟨x,y,b⟩ := R.reduced
  simp_rw [e] at x y b
  exact effect_of_coord (r.frostPin σ r.pin) (x.haze hn)
    (y.haze hn) (b.haze hn) h.sharp (by spade [s,hn])

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
