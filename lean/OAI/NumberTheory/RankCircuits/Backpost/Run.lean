/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Plates

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open Params
variable {plain : Bool} (z : Plates plain)

/-- Natural shift with good log size. -/
@[internal] def shiftPow (x : ℝˢ) : ℕˢ :=
  ★[n := z.n](⌈Real.exp (n * x)⌉₊)

theorem shiftPow_pos (x) : 0 < z.shiftPow x := by
  unfold shiftPow
  standardize; positivity

theorem size_shiftPow {x : ℝˢ} (p : 0 ≤ x) :
    z.logSize (z.shiftPow x) =ₐ[z.sharp.v] x := by
  have pn : 0 < (z.n : ℝˢ) := by trop
  have h : 0 ≤ z.logSize (z.shiftPow x) - x ∧
      z.logSize (z.shiftPow x) - x ≤ 1 / z.n := by
    unfold shiftPow logSize
    standardize with p pn
    rw [div_sub' pn.ne', le_div_iff₀ pn, zero_mul, sub_nonneg,
      div_le_div_iff_of_pos_right pn, sub_le_iff_le_add,
      ← Real.exp_le_exp, Real.exp_log (by positivity),
      ← Real.exp_le_exp (x := Real.log _), Real.exp_log (by positivity),
      Real.exp_add]
    refine ⟨Nat.le_ceil _,le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_⟩
    generalize e : _ * x = y
    have : 0 ≤ y := by rw [← e]; positivity
    nlinarith [Real.add_one_le_exp y, Real.add_one_le_exp 1]
  trop

/-- Shift multiplier in a run of digits of width x. -/
@[internal] def runFactor (x : ℝˢ) {n : ℕˢ} (i : HFin n) : ℕˢ :=
  z.shiftPow x ^ hval i

/-- Inclusion of a digit. -/
def runIn (x y : ℝˢ) {n : ℕˢ} (i : HFin n) :=
  z.vx x y (z.natMat (z.runFactor x i))

@[legal] theorem legal_runIn : Legal (@runIn plain z) := by
  unfold runIn; legal

/-- There is room for n digits of width x in width y. -/
@[trop_unfold] def Run (n : ℕˢ) (x y : ℝˢ) :=
  z.Width x ∧ z.Width y ∧ 0 ≤ x ∧ (n : ℝˢ)*x ≤ₐ[z.sharp.v] y

namespace Run
variable {z} {n : ℕˢ} {x y : ℝˢ} (h : z.Run n x y)
include h
variable [z.G.Small (HFin n)]

theorem size (i : HFin n) :
    z.logSize (z.runFactor x i) =ₐ[z.sharp.v] hval i * x := by
  have c : hcard (HFin n) = n := by standardize; simp
  have m : z.G.Mod (n : ℝˢ) := by rw [← c]; exact z.G.small_mod _
  have b : 0 ≤ (hval i : ℝˢ) ∧ (hval i : ℝˢ) < n := by standardize; simp
  have e : z.logSize (z.runFactor x i) = hval i * z.logSize (z.shiftPow x) := by
    unfold logSize runFactor
    standardize
    rw [Nat.cast_pow,Real.log_pow]
    ring
  rw [e]
  have u := z.size_shiftPow h.1.1
  have f : (hval i : ℝˢ) * z.logSize (z.shiftPow x) - hval i * x =
      hval i * (z.logSize (z.shiftPow x) - x) := by ring
  trop [z.on_sharp]

omit [z.G.Small (HFin n)] in
set_option linter.unusedSectionVars false in -- Retain Run hypothesis for dot notation
theorem pos (i : HFin n) : 0 < z.runFactor x i := by
  have p := z.shiftPow_pos x
  unfold runFactor
  standardize with p; positivity

theorem cover (i : HFin n) :
    x + z.logSize (z.runFactor x i) ≤ₐ[z.sharp.v] y := by
  have : x + hval i * x ≤ n * x := by
    have p := h.2.2.1
    standardize with p
    nlinarith [show (i.val : ℝ)+1 ≤ n by exact_mod_cast i.isLt]
  trop [h.size i]

theorem pass (i : HFin n) :
    z.Pass x y (z.natMat (z.runFactor x i)) :=
  ⟨h.1,h.2.1,z.ok_natMat _,by trop [h.cover i]⟩


theorem dim [SectionPage z] :
    (Obj.pi (fun _ : HFin n => z.V x)).dim = z.unit * z.G.res (n*x) := by
  have c : hcard (HFin n) = n := by standardize; simp
  have m : z.G.Mod (n : ℝˢ) := by rw [← c]; exact z.G.small_mod _
  rw [Obj.dim_pi (fun _ : HFin n => z.V x),
    Scale.sum_const (I := HFin n) (z.V x).dim,c,z.dim_V_mass h.1,
    Scale.res_mul m (by trop)]
  ring

theorem injective [SectionPage z] :
    (Hom.copi (z.runIn x y (n := n))).Injective := by
  have c : hcard (HFin n) = n := by standardize; simp
  have m : z.G.Mod (n : ℝˢ) := by rw [← c]; exact z.G.small_mod _
  let W := (Hom.copi (z.runIn x y (n := n))).range
  let t := fun i : ℕˢ => (i:ℝˢ)*x
  let U := fun i => (z.vx (t i) y 1).range
  have step (i : ℕˢ) (l : i ≤ n) : z.Pass (t i) y 1 := by
    have v : 0 ≤ t i ∧ t i ≤ n * x := by
      have p := h.1.1
      unfold t; standardize with p l
      exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast l) p⟩
    have width : z.Width (t i) := by trop
    exact width.pass h.2.1 (by trop)
  have d (i) (l) : (U i).dim = z.unit * z.G.res (t i) :=
    ((z.vx_inc_inj (step i l)).rank).trans (z.dim_V_mass (step i l).1)
  have jump (i : ℕˢ) (lt : i < n) : U (i+1) ⊔ W ≤ U i ⊔ W := by
    apply sup_le _ le_sup_right
    have hi : i ≤ n := lt.le
    have hi' : i+1 ≤ n := by standardize with lt; exact lt
    have p := step i hi
    have p' := step _ hi'
    have add : t i + x = t (i+1) := by unfold t; standardize; push_cast; ring

    obtain ⟨j,rfl⟩ : ∃ j : HFin n, hval j = i := by standardize with lt; exact ⟨⟨i,lt⟩,rfl⟩
    have e : z.logSize (z.runFactor x j) =ₐ[z.sharp.v] t (hval j) := h.size j
    have ok : z.Pass x (t (hval j+1)) (z.natMat (z.runFactor x j)) :=
      ⟨h.1,p'.1,z.ok_natMat _,by trop⟩
    have ok1 := p.1.pass p'.1 (by trop)
    have leftId (A : z.mat) : 1*A=A := by
      have f := z.finite
      standardize with f
      let := @Fintype.ofFinite _ f
      classical
      exact one_mul A
    intro s a ha
    obtain ⟨b,rfl⟩ := Hom.mem_range.mp ha
    obtain ⟨u,rfl⟩ := (z.vx_radix p.1 h.1 p'.1 (h.pos j) (by trop) e).2 b
    rw [Hom.copair_apply,Hom.apply_add,← Hom.comp_apply,← z.vx_mul p' ok1,← Hom.comp_apply,
      ← z.vx_mul p' ok, leftId,leftId]
    apply Sub.add_mem
    · exact (show U _ ≤ _ from le_sup_left) (Hom.apply_mem_range ..)
    · apply (show W ≤ _ from le_sup_right)
      exact Hom.mem_range.mpr ⟨_,Hom.copi_single (f := z.runIn x y) (i := j)⟩
  have l : (U n ⊔ W).dim ≤ (U 0 ⊔ W).dim := by
    rcases (show 0 ≤ n by standardize; omega).eq_or_lt with e|p
    · exact le_of_eq (congrArg (fun i => (U i ⊔ W).dim) e.symm)
    obtain ⟨i,lt,lo⟩ := Legal.nat_step (F := fun i => -(U i ⊔ W).dim) (by unfold U t; legal) p m
    rtrop [Sub.dim_mono (jump i lt)]

  have e : U 0 = ⊥ := by
    apply Sub.dim_eq_zero.mp
    rw [d 0 (by standardize; omega),show t 0 = 0 by unfold t; standardize; simp]
    rtrop
  rw [e,bot_sup_eq] at l
  rw [Hom.injective_iff_dim_le_rank, h.dim]
  rw [← d n le_rfl]
  exact (Sub.dim_mono le_sup_left).trans l

theorem fill [SectionPage z] (e : (n : ℝˢ) * x =ₐ[z.G.v] y) :
    (Hom.copi (z.runIn x y (n := n))).Bijective := by
  refine h.injective.bijective ?_
  rw [h.dim,z.dim_V_mass h.2.1]
  rw [show z.G.res ((n:ℝˢ)*x) = z.G.res y by rtrop]

end Run
end OAI.NumberTheory.RankCircuits.Square.Plates
