module

public import OAI.LieTheory.Langlands.EndExp
public import OAI.NumberTheory.Langlands.WD.Defs

/-!
# Away from the coefficient prime: realizing the monodromy formula

Abstract part of P7.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open Module WeilDegree Filter Topology

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Properties of a tame parameter used by the construction. -/
structure IsParameter (c : W → k) : Prop where
  mul (g h : W) : c (g * h) = c g + normChar W k g * c h
  frequently : ∃ᶠ g in 𝓝 (1 : W), c g ≠ 0

/-- D realizes the monodromy formula for V (the Galois representation
restricted to the Weil group). -/
def Realizes (c : W → k) (V : FRep k W) (D : WD k W) : Prop :=
  ∃ e : D ≃ₗ[k] V, ∀ w x, V.ρ w (e x) = e (endExp (c w • D.N) (D.r.ρ w x))

variable {c : W → k} {V : FRep k W} {D D' : WD k W}

theorem norm_eventually : ∀ᶠ w in 𝓝 (1 : W), normChar W k w = 1 := by
  filter_upwards [(isOpen_inertia W).mem_nhds (inertia W).one_mem] with w hw
  rw [normChar_apply, (mem_inertia W).mp hw, zpow_zero]

section Exponential

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
  {M : Module.End k X} {N : Module.End k Y}

theorem commute_exp_smul (hM : IsNilpotent M) (hN : IsNilpotent N)
    (f : X →ₗ[k] Y) (u : k) (hf : ∀ x, f (M x) = u • N (f x)) (a : k) (x : X) :
    f (endExp (a • M) x) = endExp ((a * u) • N) (f x) := by
  let := Module.compHom X (algebraMap ℚ k)
  let := Module.compHom Y (algebraMap ℚ k)
  have h : ((a * u) • N) ∘ₗ f = f ∘ₗ (a • M) := by
    ext z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hf, mul_smul]
  exact (DFunLike.congr_fun (Module.End.commute_exp_left_of_commute
    (hM.smul _) (hN.smul _) h) x).symm

theorem exp_smul_add (hM : IsNilpotent M) (a b : k) (x : X) :
    endExp (a • M) (endExp (b • M) x) = endExp ((a + b) • M) x :=
  (DFunLike.congr_fun (endExp_add_smul hM a b) x).symm

def expEquiv (hM : IsNilpotent M) (a : k) : X ≃ₗ[k] X where
  __ := endExp (a • M)
  invFun := endExp (-a • M)
  left_inv x := (exp_smul_add hM _ _ _).trans (by
    rw [neg_add_cancel, zero_smul, endExp_zero, End.one_apply])
  right_inv x := (exp_smul_add hM _ _ _).trans (by
    rw [add_neg_cancel, zero_smul, endExp_zero, End.one_apply])

end Exponential

/-- Change the WD model by an isomorphism up to scaling N. -/
theorem Realizes.change (h : Realizes c V D)
    (f : D'.r.Equiv D.r) (u : k) (hf : ∀ x, f (D'.N x) = u • D.N (f x))
    {c' : W → k} (hc : ∀ w, c' w * u = c w) :
    Realizes c' V D' := by
  obtain ⟨e, he⟩ := h
  refine ⟨f.toLinearEquiv.trans e, fun w x => ?_⟩
  change V.ρ w (e (f x)) = e (f.toLinearMap _)
  rw [commute_exp_smul D'.nilpotent D.nilpotent _ _ hf, hc, he]
  have hw := DFunLike.congr_fun (f.toIntertwiningMap.isIntertwining' w) x
  change f.toLinearMap (D'.r.ρ w x) = D.r.ρ w (f x) at hw
  rw [hw]

theorem Realizes.of_iso (h : Realizes c V D) (e : D'.Iso D) : Realizes c V D' := by
  obtain ⟨f⟩ := e
  apply h.change f.r 1 _ (fun _ => mul_one _)
  intro
  rw [one_smul]
  exact f.map_N _

theorem Realizes.shift (h : Realizes c V D) (a : k) {c' : W → k}
    (hc : ∀ w, c w + a * normChar W k w = a + c' w) :
    Realizes c' V D := by
  obtain ⟨e, he⟩ := h
  refine ⟨(expEquiv D.nilpotent a).trans e, fun w x => ?_⟩
  change V.ρ w (e (endExp (a • D.N) x)) = e (endExp (a • D.N) _)
  rw [he, commute_exp_smul D.nilpotent D.nilpotent (D.r.ρ w) (normChar W k w)
    (D.relation w), exp_smul_add D.nilpotent, exp_smul_add D.nilpotent, hc]

namespace IsParameter

theorem one (hc : IsParameter c) : c 1 = 0 := by
  have h := hc.mul 1 1
  rw [one_mul, map_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem conj (hc : IsParameter c) (g h : W) (hh : normChar W k h = 1) :
    c (g * h * g⁻¹) = c h * normChar W k g := by
  rw [hc.mul, hc.mul, map_mul, hh, mul_one, add_comm (c g), add_assoc, ← hc.mul,
    mul_inv_cancel, hc.one, add_zero, mul_comm]

variable (hc : IsParameter c) {N : End k V} (hN : IsNilpotent N)
  (he : ∀ᶠ w in 𝓝 (1 : W), V.ρ w = endExp (c w • N))

include hc hN he

private theorem commute (g : W) (x : V) :
    V.ρ g (N x) = normChar W k g • N (V.ρ g x) := by
  have hg : Tendsto (fun w => g * w * g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (show Continuous (fun w => g * w * g⁻¹) by fun_prop).tendsto 1
  obtain ⟨w, hw, h, h', hn⟩ := (hc.frequently.and_eventually
    (he.and ((hg.eventually he).and (norm_eventually (k := k))))).exists
  let e : V ≃ₗ[k] V :=
    { V.ρ g with
      invFun := V.ρ g⁻¹
      left_inv := fun y => by
        change (V.ρ g⁻¹ * V.ρ g) y = y
        rw [← map_mul, inv_mul_cancel, map_one, End.one_apply]
      right_inv := fun y => by
        change (V.ρ g * V.ρ g⁻¹) y = y
        rw [← map_mul, mul_inv_cancel, map_one, End.one_apply] }
  let φ := e.conjAlgEquiv k
  have hconj : φ (V.ρ w) = V.ρ (g * w * g⁻¹) := by rw [map_mul, map_mul]; rfl
  rw [h, h', hc.conj g w hn] at hconj
  let := Module.compHom V (algebraMap ℚ k)
  rw [endExp_eq, endExp_eq, (hN.smul _).map_exp] at hconj
  have hlog := ((hN.smul _).map φ).exp_inj (hN.smul _) hconj
  rw [map_smul, mul_smul, smul_right_inj hw] at hlog
  have hx := DFunLike.congr_fun hlog (e x)
  change V.ρ g (N (e.symm (e x))) = _ at hx
  rw [e.symm_apply_apply] at hx
  exact hx

/-- Given the exponential formula near identity, construct Deligne's WD pair. -/
theorem exists_realizes : ∃ D, Realizes c V D := by
  let r : Representation k W V := {
    toFun g := endExp (-c g • N) * V.ρ g
    map_one' := by rw [hc.one, neg_zero, zero_smul, endExp_zero, map_one, one_mul]
    map_mul' := by
      intro g h
      ext x
      simp only [End.mul_apply, map_mul]
      rw [commute_exp_smul hN hN _ _ (hc.commute hN he g), exp_smul_add hN, hc.mul,
        neg_mul, mul_comm (c h), neg_add]
  }
  have ho : (FRep.of r).OpenKer := by
    apply FRep.openKer_iff_eventually.mpr
    filter_upwards [he] with g hg
    change endExp (-c g • N) * V.ρ g = 1
    rw [hg, ← endExp_add_smul hN, neg_add_cancel, zero_smul, endExp_zero]
  have hr (g : W) (x : V) : r g (N x) = normChar W k g • N (r g x) := by
    change endExp (-c g • N) (V.ρ g (N x)) =
      normChar W k g • N (endExp (-c g • N) (V.ρ g x))
    rw [hc.commute hN he, map_smul,
      commute_exp_smul hN hN N 1 (fun _ => (one_smul _ _).symm), mul_one]
  let D : WD k W := ⟨FRep.of r, N, hN, hr, ho⟩
  refine ⟨D, LinearEquiv.refl k V, fun g x => ?_⟩
  change V.ρ g x = endExp (c g • N) (endExp (-c g • N) (V.ρ g x))
  rw [exp_smul_add hN, add_neg_cancel, zero_smul, endExp_zero, End.one_apply]

end IsParameter

end OAI.NumberTheory.Langlands.LocalWD.Away
