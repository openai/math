module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.CM
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-!
# From the tensor theorem to Mumford–Tate containment

We have shown a transferable action has prescribed effect on all rational
Hodge tensors. Hence it lies in Mumford–Tate. We formulate this on coordinates
of choice: a rational injection into the fixed marking must
intertwine the rotations and our candidate action. This handles changes of
basis. We include an optional second block of Tate weight.

For the proof, normalize by a square root of the similitude factor to remove
weight/Tate contribution. Then rational lines in arbitrary sums of tensor
powers can be handled purely on the first block. Finish by Chevalley.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Matrix Exponential Siegel Groups

variable {g d : ℕ} {τ : Mat g}

lemma dtp_even {n : Type*} [Fintype n] [DecidableEq n] {I : Matrix n n ℂ}
    (h : I * I = -1) {x : (Fin d → n) → ℂ} (ne : x ≠ 0) (hx : dtp d I *ᵥ x = 0) :
    Even d := by
  have e := tp_rot_eigen h (hx.trans (zero_smul ℂ x).symm) Real.pi
  rw [mul_zero, Complex.exp_zero, rot, Real.sin_pi, Complex.ofReal_zero, zero_smul,
    add_zero, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one, tp_smul,
    smul_mulVec, tp_one, one_mulVec] at e
  exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1) |>.mp
    (smul_left_injective ℂ ne e)

namespace SiegelAction.Transfer
variable [CMDensity] [CMArithmetic] [RectFamily] [RealizeType]
variable {f : SiegelAction} {z : ℂˣ}

theorem on_line (t : f.Transfer) (h : IsSiegel τ) (ha : IsArithmetic τ)
    (hz : z ^ 2 = f.χ) (x : (Fin d → Idx g) → ℚ)
    (hr : ∀ θ, ∃ c : ℂ, tp d (rot (cx (C τ)) θ) *ᵥ (Rat.cast ∘ x) = c • (Rat.cast ∘ x)) :
    tp d (f.M τ) *ᵥ (Rat.cast ∘ x) = (z : ℂ)^d • (Rat.cast ∘ x) := by
  have hs : cx (C τ) * cx (C τ) = -1 := by rw [← cx_mul, h.C_sq, cx_neg, cx_one]
  have hp := polarizes_J h
  have h0 := dtp_zero_of_line hs hp.skew hp.2 (by ext; simp) hr
  by_cases ne : Rat.cast (K := ℂ) ∘ x = 0
  · simp [ne]
  rw [t.hodge h ha x h0, ← hz, Units.val_pow_eq_pow_val, ← pow_mul,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (dtp_even hs ne h0))]

variable {n : Type} [DecidableEq n] [Fintype n]

theorem of_rep [Chevalley] (t : f.Transfer) (h : IsSiegel τ) (ha : IsArithmetic τ)
    (hz : z ^ 2 = f.χ)
    (A : Matrix (Idx g) n ℚ) (B : Matrix n (Idx g) ℂ) (hB : B * A.map (algebraMap ℚ ℂ) = 1)
    {G : Subgroup (GL n ℂ)} (hc : ZClosed (SetLike.coe G))
    (hd : Groups.DefinedOver ℚ (SetLike.coe G))
    (hr : ∀ θ, ∃ r ∈ G, A.map (algebraMap ℚ ℂ) * r.val = rot (cx (C τ)) θ * A.map (algebraMap ℚ ℂ))
    (m : GL n ℂ) (hm : A.map (algebraMap ℚ ℂ) * m.val = f.M τ * A.map (algebraMap ℚ ℂ)) :
    z⁻¹ • m ∈ G := by
  obtain ⟨ι, d, v, -, hv⟩ := Chevalley.powers ℚ G hc hd
  apply (hv _).mpr
  refine ⟨1, fun i => ?_⟩
  let x := tp (d i) A *ᵥ v i
  let T := A.map (algebraMap ℚ ℂ)
  have hx : Rat.cast ∘ x = tp (d i) T *ᵥ (algebraMap ℚ ℂ ∘ v i) := by
    unfold T; rw [tp_map]
    exact funext fun _ => (algebraMap ℚ ℂ).map_mulVec _ _ _
  have e := t.on_line h ha hz x fun θ => by
    obtain ⟨r, hrg, er⟩ := hr θ
    obtain ⟨a, ea⟩ := (hv _).mp hrg
    have ea' : tp (d i) r.val *ᵥ (algebraMap ℚ ℂ ∘ v i) = _ := ea i
    refine ⟨a, ?_⟩
    rw [hx, mulVec_mulVec, ← tp_mul, ← er, tp_mul, ← mulVec_mulVec, ea', mulVec_smul]
  have hi : Function.Injective ((tp (d i) T).mulVec) :=
    Function.LeftInverse.injective (g := (tp (d i) B).mulVec) fun y => by
      rw [mulVec_mulVec, ← tp_mul, hB, tp_one, one_mulVec]
  change tp (d i) ((z⁻¹ : ℂˣ).val • m.val) *ᵥ _ = _
  rw [Units.val_inv_eq_inv_val]
  apply hi
  rw [one_smul, tp_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, ← tp_mul,
    hm, tp_mul, ← mulVec_mulVec, ← hx, e, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ z.ne_zero), one_smul]

variable {l : Type} [DecidableEq l] [Fintype l]

theorem of_rep_sum [Chevalley] (t : f.Transfer) (h : IsSiegel τ) (ha : IsArithmetic τ)
    (A : Matrix (Idx g) n ℚ) (B : Matrix n (Idx g) ℂ) (hB : B * A.map (algebraMap ℚ ℂ) = 1)
    {G : Subgroup (GL (n ⊕ l) ℂ)} (hc : ZClosed (SetLike.coe G))
    (hd : Groups.DefinedOver ℚ (SetLike.coe G))
    (hw : ∀ u : ℂˣ, glSum (u • 1, u^2 • 1) ∈ G)
    (hr : ∀ θ, ∃ r : GL n ℂ, glSum (r, 1) ∈ G ∧
      A.map (algebraMap ℚ ℂ) * r.val = rot (cx (C τ)) θ * A.map (algebraMap ℚ ℂ))
    (m : GL n ℂ) (hm : A.map (algebraMap ℚ ℂ) * m.val = f.M τ * A.map (algebraMap ℚ ℂ)) :
    glSum (m, f.χ • 1) ∈ G := by
  obtain ⟨w, hw'⟩ := IsAlgClosed.exists_pow_nat_eq (f.χ : ℂ) (by decide : 0 < 2)
  have nw : w ≠ 0 := fun e => f.χ.ne_zero (by rw [← hw', e, sq, mul_zero])
  let z := Units.mk0 w nw
  have hz : z^2 = f.χ := Units.ext hw'
  let k := glSum.comp (MonoidHom.inl (GL n ℂ) (GL l ℂ))
  have hk : Regular k := regular_glSum.comp regular_monoidHom_inl
  have hei : EquivariantOver ℚ (MonoidHom.inl (GL n ℂ) (GL l ℂ)) :=
    fun σ _ _ => Prod.ext rfl (twist_one σ)
  have he : EquivariantOver ℚ k := (equivariant_glSum ℚ).comp hei
  have mem : glSum (z⁻¹ • m, 1) ∈ G :=
    t.of_rep h ha hz A B hB (hc.comap hk) (hd.comap he) hr m hm
  have mem' := G.mul_mem (hw z) mem
  have trans (v : GL n ℂ) : z • (1 : GL n ℂ) * v = z • v := Units.ext (by
    change ((z : ℂ) • (1 : Matrix n n ℂ)) * _ = (z : ℂ) • v.val
    rw [smul_mul_assoc, one_mul])
  rw [← map_mul, Prod.mk_mul_mk, mul_one, hz, trans,
    smul_inv_smul] at mem'
  exact mem'

end SiegelAction.Transfer

/-- Hodge torus parameter giving rotation by θ on AV homology
(our sign is such that π/2 gives the complex structure, i.e.
minus the Weil operator in the convention of `weilParam`). -/
def rotParam (θ : ℝ) : HT :=
  let z : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)
  (z⁻¹, z)

lemma rotParam_prod (θ : ℝ) : (rotParam θ).1 * (rotParam θ).2 = 1 := inv_mul_cancel _

variable {K : IntermediateField ℚ ℂ} {I : Type*} {n l : Type}
  [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

namespace SiegelAction.Transfer

variable [CMDensity] [CMArithmetic] [RectFamily] [RealizeType] [Chevalley]
variable {f : SiegelAction}

theorem mem_mt_sum (t : f.Transfer) (h : IsSiegel τ) (ha : IsArithmetic τ)
    (A : Matrix (Idx g) n ℚ) (B : Matrix n (Idx g) ℂ) (hB : B * A.map (algebraMap ℚ ℂ) = 1)
    (X : RSys K I n) (Y : RSys K I l) (s : HT → I)
    (hw : X.PureWeight s (-1)) (hy : ∀ z : HT, Y.T (s z) = (z.1 * z.2)⁻¹ • 1)
    (hr : ∀ θ, A.map (algebraMap ℚ ℂ) * (X.T (s (rotParam θ))).val =
      rot (cx (C τ)) θ * A.map (algebraMap ℚ ℂ))
    (m : GL n ℂ) (hm : A.map (algebraMap ℚ ℂ) * m.val = f.M τ * A.map (algebraMap ℚ ℂ)) :
    glSum (m, f.χ • 1) ∈ (X.sum Y).mt s := by
  apply t.of_rep_sum h ha A B hB (RSys.zClosed_mt ..) (RSys.definedOver_mt _ _) _ _ _ hm
  · intro u
    have := (X.sum Y).T_mem_mt s (u⁻¹,u⁻¹)
    rwa [RSys.sum_T, hw, hy, _root_.zpow_neg_one, inv_inv,
      show (u⁻¹ * u⁻¹)⁻¹ = u^2 by rw [_root_.mul_inv_rev, inv_inv, sq]] at this
  · intro θ
    refine ⟨_, ?_, hr θ⟩
    have := (X.sum Y).T_mem_mt s (rotParam θ)
    rwa [RSys.sum_T, hy, rotParam_prod, inv_one, one_smul] at this

end SiegelAction.Transfer
end OAI.NumberTheory.Transcendence.MixedTate.Andre
