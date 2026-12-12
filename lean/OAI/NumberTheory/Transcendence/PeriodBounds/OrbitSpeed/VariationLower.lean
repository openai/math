module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.VariationUpper


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
namespace Weigh

open Filter NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology Matrix.Norms.Frobenius

section Floor

variable {X : Type*} [MetricSpace X] [Space X]

lemma young (x y m : X) (t : unitInterval) (ht : (t:ℝ) < 1) :
    (t:ℝ) * (dist m y ^ 2 - dist x y ^ 2) + t^2 * dist x y^2 ≤
      dist (chord x y t) m ^ 2 := by
  have h := (sq_nonneg _).trans (cn m y t (chord x y t))
  rw [dist_chord_right] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [h]

lemma ground (x y z d : X) (g : X → X) (iso : Isometry g) (e : g d = x)
    (t : unitInterval) (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) < 1) :
    2 * ((dist z y ^ 2 - dist x y ^ 2) / t -
        2 * (dist z (chord (g x) d halfTime) / t) * dist z y) +
      dist (g x) d ^ 2 / (t:ℝ)^2 / 2 - dist (g x) x ^ 2 / (t:ℝ)^2 ≤
      dist (g (chord x y t)) (chord x y t) ^ 2 / (t:ℝ)^2 := by
  let m := chord (g x) d halfTime
  have a := young x y m t ht'
  have b := cn (g x) d halfTime (chord x y t)
  rw [coe_halfTime] at b
  have c := cross_le (chord x y t) x (g (chord x y t)) (g x)
  have f (v) : dist x (g v) = dist v d := by rw [← e,iso.dist_eq,dist_comm]
  rw [CAT.cross,f (chord x y t),dist_comm _ (g (chord x y t)),dist_comm x (g x),
    iso.dist_eq,dist_chord_left] at c
  have j := cross_le z m z y
  rw [CAT.cross,dist_self] at j
  have q : dist z y ^ 2 - 2 * dist z m * dist z y ≤ dist m y ^ 2 := by
    linarith only [j,sq_nonneg (dist m z)]
  field_simp
  linear_combination 4 * (a + b + c + (t:ℝ) * q)

local notation "R" => 𝓝[>] (0 : ℝ)

lemma close {z a b : ℝ → X} {p : ℝ}
    (u : Tendsto (fun t => dist (z t) (a t) ^ 2 / t^2) R (𝓝 p))
    (v : Tendsto (fun t => dist (z t) (b t) ^ 2 / t^2) R (𝓝 p))
    (w : Tendsto (fun t => dist (a t) (b t) ^ 2 / t^2) R (𝓝 (4*p))) :
    Tendsto (fun t => dist (z t) (chord (a t) (b t) halfTime) / t) R (𝓝 0) := by
  have k := ((u.add v).div_const 2).sub (w.div_const 4)
  rw [show (p+p)/2 - 4*p/4 = 0 by ring] at k
  have s : Tendsto (fun t => (dist (z t) (chord (a t) (b t) halfTime) / t)^2) R (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ k
    intro t
    have q := cn (a t) (b t) halfTime (z t)
    rw [coe_halfTime] at q
    linear_combination q / t^2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.sqrt_sq_eq_abs,abs_div] using s.sqrt)

lemma floor_test (x y : X) (g : ℝ → X → X) (iso : ∀ t, Isometry (g t))
    (z d : ℝ → X) (e : ∀ t, g t (d t) = x) (z0 : z 0 = x)
    {p q k : ℝ} (hz : HasDerivAt (fun t => dist (z t) y ^ 2) k 0)
    (u : Tendsto (fun t => dist (z t) (g t x) ^ 2 / t^2) R (𝓝 p))
    (v : Tendsto (fun t => dist (z t) (d t) ^ 2 / t^2) R (𝓝 p))
    (w : Tendsto (fun t => dist (g t x) (d t) ^ 2 / t^2) R (𝓝 (4*p)))
    (n : Tendsto (fun t => dist (g t x) x ^ 2 / t^2) R (𝓝 q)) :
    ∃ f : ℝ → ℝ, Tendsto f R (𝓝 (2*k + 2*p - q)) ∧
      ∀ t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 →
        f t ≤ dist (g t (chord x y t)) (chord x y t) ^ 2 / (t:ℝ)^2 := by
  have c := close (a := fun t => g t x) u v w
  have j : Tendsto (fun t => (dist (z t) y ^ 2 - dist x y ^ 2) / t) R (𝓝 k) := by
    simpa [z0,div_eq_inv_mul] using hz.tendsto_slope_zero_right
  have h : Tendsto (fun t => dist (z t) y) R (𝓝 (dist x y)) := by
    simpa [z0,Real.sqrt_sq dist_nonneg] using
      (hz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).sqrt
  rw [show 2*k + 2*p = 2*(k-2*0*dist x y) + 4*p/2 by ring]
  exact ⟨_,(((j.sub ((c.const_mul 2).mul h)).const_mul 2).add (w.div_const 2)).sub n,
    fun t => ground x y (z t) (d t) (g t) (iso t) (e t) t⟩

end Floor

/-! ### Rotation calculus -/

def bump (l t : ℝ) := √(1 + (l*t)^2)
def tip (l t : ℝ) := swing (l*t) (bump l t)
def rot (l u t : ℝ) := exp (u • tip l t)

lemma tip_sq (l t : ℝ) : tip l t * tip l t = -1 := by
  have h : ((l*t + bump l t : ℝ) : ℂ) * ((l*t - bump l t : ℝ) : ℂ) = -1 := by
    exact_mod_cast (by
      unfold bump; linarith only [Real.sq_sqrt (show 0 ≤ 1 + (l*t)^2 by positivity)]
      : (l*t + bump l t) * (l*t - bump l t) = -1)
  simp only [tip,swing_l,l_eq,map_one,two_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,h]
  rw [mul_comm,h, ← two_one]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo]

lemma rot_formula (l u t : ℝ) : rot l u t = Real.cos u • 1 + Real.sin u • tip l t := by
  let f := Complex.liftAux (tip l t) (tip_sq l t)
  have e := map_exp f f.toLinearMap.continuous_of_finiteDimensional (u * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_mul_I] at e
  simpa [rot,f,Complex.liftAux_apply,Algebra.algebraMap_eq_smul_one,
    -Complex.ofReal_cos,-Complex.ofReal_sin] using! e.symm

lemma tip_zero (l : ℝ) : tip l 0 = spin := by simp [tip,swing,bump]

lemma bump_zero (l : ℝ) : bump l 0 = 1 := by simp [bump]

lemma bump_der (l : ℝ) : HasDerivAt (bump l) 0 0 := by
  simpa using! ((((hasDerivAt_id' 0).const_mul l).fun_pow 2).const_add 1).sqrt (by simp)

lemma tip_der (l : ℝ) : HasDerivAt (tip l) (l • cross) 0 := by
  simpa using! (((hasDerivAt_id' 0).const_mul l).smul_const cross).add
    ((bump_der l).smul_const spin)

lemma cross_spin : cross * spin = -signature := by
  simp [cross,spin,l_eq,two_mul,signature_eq]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo]

def across (l u : ℝ) := l * Real.sin u * Real.cos u
def along (l u : ℝ) := l * Real.sin u ^ 2

lemma rot_der (l u : ℝ) :
    HasDerivAt (fun t => rot l u t * rot l (-u) 0)
      (across l u • cross + along l u • signature) 0 := by
  simp_rw [rot_formula,Real.cos_neg,Real.sin_neg,tip_zero]
  convert! (((tip_der l).const_smul (Real.sin u)).const_add
    (Real.cos u • 1)).mul_const _ using 1
  rw [mul_add]
  simp [across,along,mul_smul,cross_spin]
  module

lemma rot_vet (l u t : ℝ) : (rot l u t).det ≠ 0 := vet_exp _

lemma rot_mul (l u v t : ℝ) : rot l u t * rot l v t = rot l (u+v) t := (exp_smul_add ..).symm

lemma rot_inv (l u t : ℝ) : rot l u t * rot l (-u) t = 1 := by rw [rot_mul]; simp [rot]

lemma rot_sq (l u : ℝ) : (across l u)^2 + (along l u)^2 = (l * Real.sin u)^2 := by
  unfold across along
  linear_combination (l * Real.sin u)^2 * Real.sin_sq_add_cos_sq u

lemma cross_sign : SemiconjBy cross signature (-signature) := by
  simp [SemiconjBy,cross,signature_eq,two_mul]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo]

def slide (s : ℝ) := exp (s • signature)
lemma slide_vet (s : ℝ) : (slide s).det ≠ 0 := vet_exp _

lemma steer (l u p : ℝ) :
    HasDerivAt (fun t => slide (-(p*t)) * (rot l u t * rot l (-u) 0))
      (across l u • cross + (along l u - p) • signature) 0 := by
  have g : HasDerivAt (fun t => slide (-(p*t))) ((-p) • signature) 0 := by
    simp_rw [slide, ← neg_mul, mul_comm (-p),mul_smul]
    exact MExp.deriv_zero ℝ _
  convert! g.mul (rot_der l u) using 1
  simp [rot_inv,slide]
  module

open SurfaceEnergy
open scoped Cabin
local notation "R" => 𝓝[>] (0 : ℝ)

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [Cabin] {T : Therm}
local notation "Y" => ComplexState A T Bool

lemma wire_inv (x : Y) (l u t : ℝ) :
    (x.wire (rot l (-u) t)).wire (rot l u t) = x := by
  rw [← StateSpace.wire_mul (rot_vet _ _ _) (rot_vet _ _ _),rot_inv,StateSpace.wire_one]

variable [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] (sp : UnitaryActionLaws) {c : ComplexState A T Unit}
include sp

lemma axis_price (h : Edge c c) (r s : ℝ) :
    psq c c (r • cross + s • signature) = (r^2 + s^2) * psq c c cross := by
  obtain ⟨_,g⟩ := h.gem
  have e := g.reading.square_wire g.reading tariff (vet_unitary sp.cayley_unitary)
    (equal_wire h.1 sp.cayley_unitary) cayley_cross
  have a : SemiconjBy cross cross cross := rfl
  have f := g.reading.square_wire g.reading tariff vet_cross (Tape.cross_pair c c)
    ((a.smul_right r).add_right (cross_sign.smul_right s))
  rw [g.read_sq,g.read_sq]
  simp [e] at f ⊢
  linarith only [f]

lemma angular (h : Edge c c) (l u p : ℝ) :
    Tendsto (fun t => dist ((pair c c).wire (slide (p*t)))
        ((pair c c).wire (rot l u t)) ^ 2 / t^2)
      R (𝓝 (((across l u)^2 + (along l u - p)^2) * psq c c cross)) := by
  obtain ⟨_,g⟩ := h.gem
  rw [← axis_price sp h,g.read_sq]
  refine ((g.reading.velocity _ _ ?_ (steer l u p) ?_).mono_left
    (nhdsGT_le_nhdsNE 0)).congr (fun t => ?_)
  · simp [slide,rot_inv]
  · exact .of_forall fun t => by simp [general,Matrix.det_mul,slide_vet,rot_vet]
  · have f : (pair c c).wire (rot l (-u) 0) = pair c c := equal_wire h.1 (by
      rw [rot,tip_zero]; exact exp_unitary spin_skew _)
    have s : slide (-(p*t)) * slide (p*t) = 1 := by
      rw [slide,slide, ← exp_smul_add,neg_add_cancel]; simp
    rw [StateSpace.wire_mul (slide_vet _) (by simp [Matrix.det_mul,rot_vet]),
      StateSpace.wire_mul (rot_vet _ _ _) (rot_vet _ _ _),f]
    conv_rhs =>
      rw [← (StateSpace.isometry_wire (slide_vet (-(p*t)))).dist_eq,
        ← StateSpace.wire_mul (slide_vet _) (slide_vet _),s,StateSpace.wire_one,dist_comm]

lemma rotated (h : Edge c c) (l u : ℝ) :
    Tendsto (fun t => dist ((pair c c).wire (rot l u t)) (pair c c) ^ 2 / t^2)
      R (𝓝 ((l * Real.sin u)^2 * psq c c cross)) := by
  simpa [slide,StateSpace.wire_one,dist_comm,rot_sq] using angular sp h l u 0

omit [Digit] [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] sp in
def tailwind (δ n l u : ℝ) :=
    2 * (δ * along l u) + 2 * ((across l u)^2 * n) - (l * Real.sin u)^2 * n

lemma floor (h : Edge c c) {y : Y} {δ : ℝ}
    (k : HasDerivAt (fun t => dist ((pair c c).wire (slide t)) y ^ 2) δ 0)
    (l u : ℝ) :
    ∃ f : ℝ → ℝ, Tendsto f R (𝓝 (tailwind δ (psq c c cross) l u)) ∧
      ∀ t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 →
        f t ≤ sway (chord (pair c c) y t) (rot l u t) ^ 2 / (t:ℝ)^2 := by
  refine floor_test (pair c c) y (fun t => StateSpace.wire (rot l u t))
    (fun t => StateSpace.isometry_wire (rot_vet _ _ _))
    (fun t => (pair c c).wire (slide (along l u*t))) _
    (wire_inv _ l u) (by simp [slide,StateSpace.wire_one]) ?_ ?_ ?_ ?_ (rotated sp h l u)
  · have k' : HasDerivAt (fun t => dist ((pair c c).wire (slide t)) y ^ 2)
        δ (along l u * 0) := by simpa
    simpa [Function.comp_def] using k'.comp 0 ((hasDerivAt_id' 0).const_mul (along l u))
  · simpa using angular sp h l u (along l u)
  · simpa [across,along] using angular sp h l (-u) (along l u)
  · rw [← mul_assoc,
      show 4 * across l u ^ 2 = (l * Real.sin (u+u)) ^ 2 by rw [Real.sin_add,across]; ring]
    refine (rotated sp h l (u+u)).congr fun t => ?_
    conv_rhs =>
      rw [← (StateSpace.isometry_wire (rot_vet l u t)).dist_eq,wire_inv,
        ← StateSpace.wire_mul (rot_vet _ _ _) (rot_vet _ _ _),rot_mul]

end Weigh
end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
