/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Residue
public import OAI.NumberTheory.RankCircuits.NSA.Present

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Legality of residue field operations

Legal plots are families admitting legal lifts. Comparison, equality,
totalized residue, totalized inversion and of course the coefficient
field section are *not* assumed legal.
-/

namespace Scale

instance (G : Scale) : Law G.R (Space.witness (internalSpace Dyn.{0})) :=
  Law.present (fun x y => G.Mod x ∧ y = G.res x)

instance (G : Scale) : AllLegal G.R :=
  ⟨fun x => legal_present (legal_all x.val) ⟨x.mod,(res_val _).symm⟩⟩

variable {I : Obj} {G : Scale}

theorem legal_res_of_mod {f : I → ℝˢ} (hf : Legal f) (hm : ∀ i, G.Mod (f i)) :
    Legal (fun i => G.res (f i)) :=
  legal_family_present _ _ _ hf fun i => ⟨hm i,rfl⟩

end Scale

variable {G : Scale}

theorem Legal.liftRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, (∀ i, G.Mod (g i)) ∧ f = fun i => G.res (g i) := by
  obtain ⟨g,hg,h⟩ := (legal_family_present_iff _ f).mp hf
  obtain ⟨g,rfl⟩ := hg.internal
  exact ⟨g,fun i => (h i).1,funext fun i => (h i).2⟩

theorem legal_of_approx {I : Obj} {f : I → G.R}
    (g : I → ℝˢ) (hg : Legal g) (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    Legal f :=
  legal_family_present _ _ _ hg fun i =>
    ⟨by trop only [h i], (Scale.res_eq (h i)).symm⟩

theorem Legal.approxRes {I : Obj} [Testable I] {f : I → G.R} (hf : Legal f) :
    ∃ g : I ⟶ᵢ ℝˢ, ∀ i, g i =ₐ[G.v] (f i).val := by
  obtain ⟨g,h,rfl⟩ := hf.liftRes
  exact ⟨g,fun i => Scale.res_approx (h i)⟩

namespace Scale

@[trop_unfold] def res' (G : Scale) (x : ℝˢ) (_h : G.Mod x) := G.res x

@[legal] theorem legal_res' : Legal (res' G) := by
  legal_intro I x hx h _h
  exact plot_iff_legal.mpr (legal_res_of_mod hx.asLegal h)

/-- Lift legality of a binary operation. -/
theorem legal_binary {f : G.R → G.R → G.R} (g : ℝˢ → ℝˢ → ℝˢ) (lg : Legal g)
    (h : ∀ x y, G.Mod x → G.Mod y →
      G.Mod (g x y) ∧ G.res (g x y) = f (G.res x) (G.res y)) : Legal f := by
  legal_intro I x hx y hy
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  obtain ⟨y,n,rfl⟩ := hy.asLegal.liftRes
  exact (plot_present _ _).mpr ⟨fun i => g (x i) (y i), by legal,
    fun i => (h _ _ (m i) (n i)).imp id Eq.symm⟩

@[legal] theorem legal_add : Legal (fun x y : G.R => x+y) :=
  legal_binary (fun x y => x+y) (by legal)
    fun _ _ h k => ⟨h.add k, res_add h k⟩

@[legal] theorem legal_sub : Legal (fun x y : G.R => x-y) :=
  legal_binary (fun x y => x-y) (by legal)
    fun _ _ h k => ⟨h.sub k, res_sub h k⟩

@[legal] theorem legal_mul : Legal (fun x y : G.R => x*y) :=
  legal_binary (fun x y => x*y) (by legal)
    fun _ _ h k => ⟨h.mul k, res_mul h k⟩

@[legal] theorem legal_max : Legal (fun x y : G.R => max x y) :=
  legal_binary (fun x y => max x y) (by legal)
    fun _ _ h k => ⟨h.max k, res_max h k⟩

@[legal] theorem legal_min : Legal (fun x y : G.R => min x y) :=
  legal_binary (fun x y => min x y) (by legal)
    fun _ _ h k => ⟨h.min k, res_min h k⟩

@[legal] theorem legal_neg : Legal (fun x : G.R => -x) := by
  simp_rw [← zero_sub]
  legal

@[legal] theorem legal_abs : Legal (fun x : G.R => |x|) := by
  change Legal (fun x : G.R => max x (-x))
  legal

@[legal] theorem legal_pow (n : ℕ) : Legal (fun x : G.R => x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; legal
  | succ n ih =>
    have : Legal (fun x : G.R => x^n) := ih
    simp only [pow_succ]
    legal

-- constant denominator
@[legal] theorem legal_div_const (y : G.R) : Legal (fun x : G.R => x/y) := by
  simp_rw [div_eq_mul_inv]
  legal

@[trop_unfold] def invNZ (x : G.R) (_h : x ≠ 0) : G.R := x⁻¹

@[legal] theorem legal_invNZ : Legal (invNZ (G:=G)) := by
  legal_intro I x hx h _h
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  refine (plot_present _ _).mpr ⟨fun i => (x i)⁻¹, by legal, fun i => ?_⟩
  have hi : ¬ G.Tiny (x i) :=
    fun hi => h i (res_eq (by rw [R.val_zero]; trop))
  exact ⟨by trop, (res_inv (m i) hi).symm⟩

/-- Small for a scale: hyperfinite and moderate-cardinality. -/
class Small (G : Scale) (I : Obj.{u}) : Prop where
  finite : HFinite I
  mod : G.Mod (hcard I)


theorem small_hFinite (G : Scale) (I : Obj.{u}) [G.Small I] : HFinite I :=
  Small.finite G

theorem small_mod (G : Scale) (I : Obj.{u}) [G.Small I] : G.Mod (hcard I) :=
  Small.mod


theorem testable_of_bound {I : Obj} [fin : HFinite I]
    (h : (hcard I : ℝˢ) ≤ horizonH) : Testable I := by
  unfold horizonH at h
  exact ⟨fin,1,by standardize with h; rw [pow_one]; exact_mod_cast h⟩

-- Low priority: also try scale-smallness to infer testability.
-- We intentionally try with an undetermined input (hence local exception to
-- synth-order heuristic): e.g., instance search can often fill in G
-- from a local instance. We add the bottom case for instances proving
-- smallness at all scales. In tricky cases use Small.testable explicitly.
set_option synthInstance.checkSynthOrder false in
instance (priority := 5) Small.testable (G : Scale) (I : Obj) [G.Small I] : Testable I :=
  have := G.small_hFinite I
  testable_of_bound (by trop only [G.small_mod I, G.below])

instance (priority := 6) (I : Obj) [(⊥ : Scale).Small I] : Testable I :=
  Small.testable ⊥ I

def R.sqrt (x : G.R) : G.R := G.res (hsqrt x.val)

theorem res_sqrt_props {x : ℝˢ} (hx : G.Mod x) :
    0 ≤ G.res (hsqrt x) ∧ (G.res (hsqrt x))^2 = max (G.res x) 0 := by
  have h : G.Mod (hsqrt x) := by trop
  constructor
  · rw [← G.res_zero, res_le_iff G.mod_zero h]; trop
  · rw [← res_pow h, (trop_hsqrt _).2, res_max hx G.mod_zero, res_zero]

theorem R.sqrt_props (x : G.R) : 0 ≤ x.sqrt ∧ x.sqrt^2 = max x 0 := by
  simpa [sqrt] using res_sqrt_props x.mod

@[simp, trop_trigger R.val] theorem R.val_sqrt (x : G.R) :
    x.sqrt.val = hsqrt x.val := by
  have t : 0 ≤ x.sqrt.val := x.sqrt_props.1
  apply (sq_eq_sq₀ t (trop_hsqrt _).1).mp
  rw [(trop_hsqrt _).2, ← R.val_pow, x.sqrt_props.2]
  rfl

theorem res_sqrt {x : ℝˢ} (hx : G.Mod x) :
    G.res (hsqrt x) = (G.res x).sqrt :=
  have h := res_sqrt_props hx
  have k := (G.res x).sqrt_props
  (sq_eq_sq₀ h.1 k.1).mp (h.2.trans k.2.symm)

@[legal] theorem legal_sqrt : Legal (R.sqrt (G:=G)) := by
  legal_intro I x hx
  obtain ⟨x,m,rfl⟩ := hx.asLegal.liftRes
  exact (plot_present _ _).mpr ⟨fun i => hsqrt (x i), by legal,
    fun i => ⟨by trop only [m i], (res_sqrt (m i)).symm⟩⟩

end Scale
end OAI.NumberTheory.RankCircuits.NSA
