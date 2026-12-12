module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSpaces

/-! # Linearization along slope limits

Application: tangent-space upper bounds on both spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open Depth Arith.Local Topology Filter

variable {p : Nat.Primes} {G : Model n} {H : Subgroup (GL n ℤ_[p])}

local notation "q" => Qpbar p
local notation "ι" => algebraMap ℚ_[p] q

abbrev glq (p : Nat.Primes) : GL n ℤ_[p] →* GL n (Qpbar p) :=
  GeneralLinearGroup.map (Zp_Qpbar p)

variable {X : Matrix n n ℚ_[p]} {x : ℕ → GL n ℤ_[p]}
  (h : Tendsto (fun k ↦ Depth.slope p k (x k)) atTop (𝓝 X))
include h

lemma slopeLimit_inv :
    Tendsto (fun k ↦ Depth.slope p k (x k)⁻¹) atTop (𝓝 (-X)) := by
  simp only [slope_inv]
  have t := ((mat_continuous p).tendsto _).comp (tendsto_one p h).inv
  simpa only [Function.comp_apply,inv_one,map_one,mul_one] using (h.mul t).neg

lemma slopeLimit_entry (i j) :
    Tendsto (fun k ↦ ((glq p (x k)).val i j - (1 : Matrix n n q) i j) / (p.val : q)^k)
      atTop (𝓝 (ι (X i j))) := by
  have c : Continuous (fun X : Matrix n n ℚ_[p] ↦ ι (X i j)) :=
    (continuous_algebraMap ℚ_[p] q).comp (by fun_prop)
  refine ((c.tendsto _).comp h).congr (fun k ↦ ?_)
  simp only [Function.comp_apply,Depth.slope,Matrix.smul_apply,smul_eq_mul,map_mul,map_pow,
    map_inv₀,map_natCast,Matrix.sub_apply,map_sub,div_eq_inv_mul, inv_pow]
  congr 2
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

lemma slopeLimit_glEntry (u : Bool × n × n) :
    Tendsto (fun k ↦ (glEntries (glq p (x k)) u - glEntries 1 u) / (p.val : q)^k)
      atTop (𝓝 (entry u (X.map ι))) := by
  rcases u with ⟨_|_,i,j⟩
  · exact slopeLimit_entry h i j
  simp only [glEntries, ← map_inv, inv_one, entry_apply]
  simpa using slopeLimit_entry (slopeLimit_inv h) i j

omit h in
lemma limit_of_slope {a : ℕ → q} {b z : q}
    (ha : Tendsto (fun k ↦ (a k - b) / (p.val : q)^k) atTop (𝓝 z)) :
    Tendsto a atTop (𝓝 b) := by
  have hn : (p.val : q) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have t : Tendsto (fun k ↦ (p.val : q)^k) atTop (𝓝 0) := by
    have tq := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p.val : ℚ_[p])) (r_lt p)
    simpa [Function.comp_def] using ((continuous_algebraMap ℚ_[p] q).tendsto _).comp tq
  simpa [div_mul_cancel₀,hn] using (ha.mul t).add_const b

lemma slopeLimit (f : Eqn n q) :
    Tendsto (fun k ↦ (atGL f (glq p (x k)) - atGL f 1) / (p.val : q)^k)
      atTop (𝓝 (lin f (X.map ι))) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atGL,lin_C]
  | add f g hf hg =>
    rw [lin_add, LinearMap.add_apply]
    refine (hf.add hg).congr (fun k ↦ ?_)
    simp only [atGL,map_add]
    ring
  | mul_X f u hf =>
    rw [lin_mul,lin_X]
    simp only [atGL,map_mul,MvPolynomial.eval_X]
    have hx := slopeLimit_glEntry h u
    refine ((hf.mul (limit_of_slope hx)).add (tendsto_const_nhds.mul hx)).congr (fun k ↦ ?_)
    simp only [atGL]
    ring

omit h

lemma tangent_slope {a : ℕ} {eqns : Fin a → Eqn n q}
    (inG : (H : Set (GL n ℤ_[p])) ⊆ G.pts ℤ_[p])
    (heq : ∀ i, ∀ y ∈ G.pts q, atGL (eqns i) y = 0) :
    slopeSpace p H ≤ tangent eqns := by
  apply extend_le
  intro U hU
  obtain ⟨x,hx,lim⟩ := (mem_space p).mp hU
  rw [mem_tangent]
  intro i
  refine tendsto_nhds_unique (slopeLimit lim (eqns i)) ?_
  have e (y) (hy : y ∈ H) : atGL (eqns i) ((glq p) y) = 0 :=
    heq i _ (G.map_mem _ (inG hy))
  exact tendsto_const_nhds.congr fun k ↦ by
    rw [← map_one (glq p), e _ (hx k), e _ H.one_mem, sub_self,zero_div]

omit [Fintype n] [DecidableEq n] in
def um (A : Matrix n n ℤ_[p]) : Matrix n n (UR.O p) :=
  A.map (algebraMap _ _)

lemma val_um (A : Matrix n n ℤ_[p]) :
    (um A).map (UR.inc p) = (ι).mapMatrix (valMat p A) := by
  ext i j; exact UR.inc_Zp p _

lemma red_um (A : Matrix n n ℤ_[p]) :
    (um A).map (UR.red p) = (castF p).mapMatrix (Depth.red p A) := by
  ext i j; exact UR.red_Zp p _

lemma tangent_layer {a : ℕ} {eqns : Fin a → Eqn n (UR.O p)}
    (hp : Deep p 1)
    (hs : slopeSpace p H ≤ tangent (eqs (UR.inc p) eqns)) :
    layerSpace p H ≤ tangent (eqs (UR.red p) eqns) := by
  apply extend_le
  intro U hU
  obtain ⟨A,hA,rfl⟩ := layer_le p H hp hU
  rw [← red_um, mem_tangent]
  intro i
  rw [eqs,lin_map]
  suffices lin (eqns i) (um A) = 0 by rw [this,map_zero]
  apply UR.inc_injective
  rw [← lin_map, val_um, map_zero]
  exact (mem_tangent _ _).mp (hs (mem_extend _ hA)) i

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
