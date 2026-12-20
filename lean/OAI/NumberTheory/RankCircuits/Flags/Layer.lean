/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Piece

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Growth

namespace NSA.Piece

variable {G : Scale}

/-- Rectangular pulse on (a,b]. -/
def pulse (a b : ℝˢ) (ma : G.Mod a) (mb : G.Mod b) (y : G.R) :=
  make (fun t => if a < t ∧ t ≤ b then y else 0) (by legal) a b ma mb
    (fun _ h => ite_eq_right h)

@[legal] theorem legal_pulse : Legal (@pulse G) := by unfold pulse; legal

@[layer_val] theorem pulse_val (a b ma mb) (y : G.R) (t) :
    pulse a b ma mb y t = if a < t ∧ t ≤ b then y else 0 := rfl

open Tally in
theorem integral_pulse (a b ma mb) (y : G.R) :
    (pulse a b ma mb y).integral = max (G.res b - G.res a) 0 * y := by
  rw [integral_eq ma mb (show (pulse a b ma mb y).On a b from fun _ h => ite_eq_right h),
    ← Scale.reval_line_const ma mb y]
  focus_sum +ae
  intro t ht; exact ite_eq_left (Scale.line_supp ht)

theorem eq_zero_of_not_mod (F : Piece G) (t) (h : ¬ G.Mod t) : F t = 0 :=
  let ⟨_,_,s⟩ := F.support
  s _ (by trop)

variable {F H : Piece G}

open HMeasure Tally in
theorem integral_ale {s : G.R}
    (h : ∀ t, F t ≤ H t ∨ (F t ≤ₐ[s] H t ∧ t ≼ₐ[s.val] 1)) :
    F.integral ≤ₐ[s] H.integral := by
  obtain ⟨b,mb,sF,sH⟩ := common F H
  let μ := G.line (-b) b mb.neg mb
  rcases em (∀ t ∈ supp μ, F t ≤ H t) with z|z
  · have : F.integral ≤ H.integral := by
      rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH]
      focus_sum +ae; exact z
    rtrop only [this]
  push Not at z
  obtain ⟨x,hx,px⟩ := z
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Nonempty (SupportObj μ) := ⟨isub x (HFinset.mem_pred.mpr hx)⟩
  obtain ⟨i,mx⟩ := Legal.exists_max (f := fun i : SupportObj μ => F (ival i) - H (ival i)) (by legal)
  let w := ival i
  let d := F w - H w
  have m (t) (ht : t ∈ supp μ) : F t - H t ≤ d := by
    simpa only [ival_isub] using mx (isub t (HFinset.mem_pred.mpr ht))
  have p : 0 < d := (sub_pos.mpr px).trans_le (m x hx)
  have t : d ≺ₐ[s] 1 := by unfold d at *; rtrop only [p,h w]
  let B := d.sqrt⁻¹
  have sp := d.sqrt_props
  have g : (1 : G.R) ≺ₐ[s] B := by unfold B; trop only [sp,t,p]
  have n : 0 ≤ B := by unfold B; trop only [sp]
  have v : B*d ≺ₐ[s] 1 := by unfold B; trop only [sp,t,p]
  let c := min b B.val
  have mc : G.Mod c := mb.min B.mod
  let K := pulse (-c) c mc.neg mc d
  have cb : c ≤ b := min_le_left ..
  have sK : K.On (-b) b := fun x hx => ite_eq_right (by trop only [cb,hx])
  have e : K.integral ≺ₐ[s] 1 := by
    rw [integral_pulse,Scale.res_neg]
    have : G.res c ≤ B := by rtrop only [mc,show c ≤ B.val from min_le_right ..]
    trop only [this,p,n,v]
  have l : F.integral ≤ H.integral + K.integral := by
    rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH,integral_eq mb.neg mb sK]
    focus_sum +ae
    intro y hy
    rw [pulse_val]
    split
    · exact (sub_le_iff_le_add'.mp (m y hy))
    · rename_i z
      unfold c at z
      rtrop only [Scale.line_supp hy,z,g,n,h y]
  trop only [e,l]

namespace Layer

class Rule (R : G.R → G.R → Prop) where
  Goal : ℝˢ → G.R → G.R → Prop
  at_zero (t) : Goal t 0 0
  up {F H : Piece G} :
    (∀ t, Goal t (F t) (H t)) → R F.integral H.integral

instance : Rule (G := G) (· ≤ ·) := ⟨fun _ => (· ≤ ·), fun _ => le_rfl, integral_le⟩
instance : Rule (G := G) Eq :=
  ⟨fun _ => Eq, fun _ => rfl, fun h => congrArg integral (ext h)⟩

instance (s : G.R) : Rule (AlmostLE s) :=
  ⟨fun t x y => x ≤ y ∨ (x ≤ₐ[s] y ∧ t ≼ₐ[s.val] 1),
   fun _ => Or.inl le_rfl, integral_ale⟩

instance (s : G.R) : Rule (AlmostEq s) where
  Goal t x y := x = y ∨ (x =ₐ[s] y ∧ t ≼ₐ[s.val] 1)
  at_zero _ := Or.inl rfl
  up h := AlmostLE.antisymm
    (integral_ale fun t => by rtrop only [h t])
    (integral_ale fun t => by rtrop only [h t])

def Check (R : G.R → G.R → Prop) [q : Rule R] (F H : Piece G) : Prop :=
  ∀ t, q.Goal t (F t) (H t)

variable {R : G.R → G.R → Prop} [q : Rule R]

theorem withMod (h : ∀ t, G.Mod t → q.Goal t (F t) (H t)) : Check R F H := by
  intro t
  by_cases m : G.Mod t
  · exact h t m
  rw [eq_zero_of_not_mod _ _ m,eq_zero_of_not_mod _ _ m]
  exact q.at_zero t

theorem both (h : Check R F H) : R F.integral H.integral := q.up h
theorem right (h : Check R 0 H) : R 0 H.integral := integral_zero ▸ q.up h
theorem left (h : Check R F 0) : R F.integral 0 := integral_zero ▸ q.up h

universe u
variable {I : Obj.{u}}

@[layer_val] theorem mix_val (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (x : I → Piece G) (lx : Legal x) (t) :
    mix μ x lx t = reval μ (fun i => x i t) := rfl

attribute [layer_val] zero_val add_val sub_val neg_val smul_val mulRight_val div_val

end Layer
end NSA.Piece

open NSA Piece

open Lean Meta Elab Tactic in
scoped elab "layer_legal" : tactic =>
  withTransparency .default (NSA.evalLegal Syntax.missing)
/-- Try pulling/merging linear layer integrals throughout the goal
(bottom up via simp). -/
scoped macro "merge_layers" : tactic => `(tactic|
  simp +zeta -failIfUnchanged -decide (disch := layer_legal) only
    [rexpect,Scale.sum,Scale.sumOn,layer_integral,
     ← integral_mix, ← integral_add, ← integral_sub, ← integral_neg,
     ← integral_mulRight, ← integral_div, ← integral_smul])

scoped macro "layer_reduce" : tactic => `(tactic|
  first
  | with_reducible_and_instances apply Layer.both
  | with_reducible_and_instances apply Layer.right
  | with_reducible_and_instances apply Layer.left)

scoped macro "layer_finish" : tactic => `(tactic|
  simp -failIfUnchanged only [Layer.Rule.Goal,layer_val])

/-- `layer t` to prove an equality or ≤ inequality of layer
integrals. `layer t m` for just t moderate (m: G.Mod t).

* `merge_layers` via simp with `layer_integral` set, folding linear
  expressions and moving through NSA sums (reval). Discharges side
  conditions by `legal` (default transparency).
* Once both sides are Piece.integral (or one of them zero), asks
  for a density comparison at t. Simplifies via `layer_val`.
* For approximate comparisons à la trop: asks for either the exact
  comparison, or an approximate comparison **and t moderate at
  that scale**.

Limitations of the merge phase: bottom-up throughout the goal.
At a product either factor may be a layer. Side-condition failures
(show with trace.Meta.Tactic.simp) may prevent merging. Rewriting
can affect other side conditions, such as existing legal instances.
Doesn't try extracting scalar slack automatically; use
`Piece.pulse` or `Piece.stair` to integrate simple steps. -/
scoped syntax &"layer" ppSpace ident (ppSpace colGt ident)? : tactic

macro_rules
  | `(tactic| layer $t:ident $m:ident) => `(tactic|
      merge_layers <;> (layer_reduce; apply Layer.withMod; intro $t:ident $m; layer_finish))
  | `(tactic| layer $t:ident) => `(tactic|
      merge_layers <;> (layer_reduce; intro $t:ident; layer_finish))

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.NSA.Piece

variable {G : Scale}

/-- Signed interval from 0 to b. -/
def stair (b : ℝˢ) (mb : G.Mod b) (y : G.R) :=
  pulse 0 b G.mod_zero mb y - pulse b 0 mb G.mod_zero y

@[legal] theorem legal_stair : Legal (@stair G) := by unfold stair; legal

@[layer_val]
theorem stair_val (b mb) (y : G.R) (t) :
    stair b mb y t = (if t ≤ b then y else 0) - (if t ≤ 0 then y else 0) := by
  rw [stair,sub_val,pulse_val,pulse_val]
  by_cases h : t ≤ b <;> by_cases k : t ≤ 0 <;> simp [h,k,← not_le]

theorem integral_stair (b mb) (y : G.R) :
    (stair b mb y).integral = G.res b * y := by
  rw [stair,integral_sub,integral_pulse,integral_pulse,Scale.res_zero,← sub_mul]
  congr 1; cash

@[layer_val] theorem make_val (f : ℝˢ → G.R) (l a b ma mb s t) :
    make f l a b ma mb s t = f t := rfl

end OAI.NumberTheory.RankCircuits.NSA.Piece
