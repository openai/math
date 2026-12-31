module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pin

/-!
# Transport blocks on meromorphic squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

open Step Step.Edge

/-- Block of the K matrix evaluated at the tag. -/
def brush (d : Square n E B) (x y : Step n E) (γ α : Tag p K) (e : E) (hi : Bool) :=
  α.theta.mapMatrix (y.block e hi (d.K x γ.mer))

lemma Coheres.brush {d d' : Square n E B}
    {P : x.Edge γ.mer} {Q U : y.Edge α.mer} {V : x.Edge γ.mer}
    (h : d.Coheres d' P Q U V) (hα : IsRegular α.mer)
    (hd : d.Valid x y γ.mer α.mer) (hd' : d'.Valid x y γ.mer α.mer)
    (e : E) (hi : Bool) :
    notes y α e hi U * d.brush x y γ α e hi =
      d'.brush x y γ α e hi * notes y α e hi Q :=
  h.block hd hd' hα α.theta α.theta_alpha e hi

/-- K diagonal blocks are the fixed normalization scalars. -/
def Centered (d : Square n E B) (y : Step n E)
    {L} (π : MerPin x γ α L) :=
  ∀ e hi, d.brush x y γ α e hi = Matrix.scalar _ (α.theta (π.scale e).val)

variable {d : Square n E (WB p K)} {L : ℝ}

lemma det_scalar {I S : Type} [Fintype I] [DecidableEq I] [CommRing S] (r : S) :
    (Matrix.scalar I r).det = r ^ Fintype.card I := by simp [Matrix.scalar_apply]

lemma Centered.unit {π : MerPin x γ α L} (h : d.Centered y π) (e hi) :
    IsUnit (d.brush x y γ α e hi) := by
  rw [h e hi]
  exact (((π.scale e).isUnit.map _).map _)

lemma Centered.det_ne {π : MerPin x γ α L} (h : d.Centered y π) (e hi) :
    (d.brush x y γ α e hi).det ≠ 0 :=
  ((h.unit e hi).map Matrix.detMonoidHom).ne_zero

private lemma center_scalar (z : MatFamily n E B) (e hi)
    (r : Untilt α.primitive) (hz : α.theta.mapMatrix (z e) = Matrix.scalar _ r) :
    α.theta.mapMatrix (y.block e hi z) = Matrix.scalar _ r := by
  change (α.theta.mapMatrix (z e)).submatrix Subtype.val Subtype.val = _
  rw [hz]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
    Subtype.val_injective.eq_iff]

lemma centered (y : Step n E) (π : MerPin x γ α L)
    (ha : d.a = outerA x π.value d.g π.scale) :
    d.Centered y π :=
  fun _ _ => center_scalar _ _ _ _ (map_K_outer π.dvd ha α.theta_alpha _)

lemma swap_centered (hd : d.Valid x y γ.mer α.mer) (hγ : IsRegular γ.mer)
    (ρ : MerPin y α γ L) (hc : d.c = outerC y ρ.value d.g ρ.scale) :
    d.swap.Centered x ρ := by
  intro e hi
  rw [brush,(hd.swap.across hγ).block_eq]
  exact center_scalar _ _ _ _ (map_swap_T_outer ρ.dvd hc γ.theta_alpha _)

private lemma brush_actual_det (d : Square n E A)
    (x y : Step n E) (γ α : Tag p K) (e hi) :
    ((d.map WB.of).brush x y γ α e hi).det =
      (Untilt.eval α.primitive (y.block e hi (d.K x γ.α)).det : Untilt α.primitive) := by
  have h : (d.map WB.of).K x γ.mer = MatFamily.map WB.of (d.K x γ.α) := by
    simp [Square.K,map,Tag.mer,Step.map_shrink,← map_inv]
  rw [brush,h,Step.block_map, ← RingHom.map_det, ← RingHom.map_det, Tag.theta_of]

lemma Centered.offset {π : MerPin x γ α L} (h : d.Centered y π)
    (d₀ : Square n E A) :
    d₀.offset x y γ α =
      Real.log ‖(d.brush x y γ α y.factor false).det‖ -
      Real.log ‖((d₀.map WB.of).brush x y γ α y.factor false).det‖ := by
  rw [Square.offset,h _ _,det_scalar,brush_actual_det,
    norm_pow,Real.log_pow,π.theta_scale_log]
  ring!

variable {P : x.Edge γ.mer} {Q U : y.Edge α.mer} {V : x.Edge γ.mer}

lemma Coheres.pitch_offset {π : MerPin x γ α L} {d₀ : Square n E A}
    (h : d.Coheres (d₀.map WB.of) P Q U V) (hα : IsRegular α.mer)
    (hd : d.Valid x y γ.mer α.mer) (hd₀ : d₀.Valid x y γ.α α.α) (hc : d.Centered y π) :
    U.pitch y.factor false = Q.pitch y.factor false + d₀.offset x y γ α := by
  have he := congrArg Matrix.det (h.brush hα hd (hd₀.map WB.of) y.factor false)
  rw [Matrix.det_mul,Matrix.det_mul] at he
  have h₁ := notes_det_ne U y.factor false
  have h₂ := hc.det_ne y.factor false
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp (he ▸ (mul_ne_zero h₁ h₂))
  replace he := congrArg (fun a => Real.log ‖a‖) he
  simp only [norm_mul] at he
  rw [Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂),
      Real.log_mul (norm_ne_zero_iff.mpr h₃) (norm_ne_zero_iff.mpr h₄)] at he
  rw [hc.offset d₀,pitch,pitch]
  linarith

lemma Coheres.thin_iff {π : MerPin x γ α L} {d' : Square n E B}
    (h : d.Coheres d' P Q U V) (hα : IsRegular α.mer)
    (hd : d.Valid x y γ.mer α.mer) (hd' : d'.Valid x y γ.mer α.mer)
    (hc : d.Centered y π) (hc' : d'.Centered y π) (b : ℝ) :
    U.Thin b ↔ Q.Thin b := by
  have he (e hi) : notes _ _ e hi U = notes _ _ e hi Q := by
    apply (hc.unit e hi).mul_left_cancel
    rw [hc _ _, Matrix.scalar_comm _ (fun _ => .all ..) (notes _ _ e hi U),
      ← hc _ _, h.brush hα hd hd',hc _ _,hc' _ _]
  have hi (e hi) : notes _ _ e hi U⁻¹ = notes _ _ e hi Q⁻¹ := by
    apply ((Group.isUnit U).map (notes _ _ e hi)).mul_left_cancel
    rw [← map_mul,mul_inv_cancel,he,← map_mul,mul_inv_cancel]
  constructor
  · exact fun hu => ⟨fun _ _ _ _ => by rw [← he]; exact hu.1 ..,
      fun _ _ _ _ => by rw [← hi]; exact hu.2 ..⟩
  · exact fun hq => ⟨fun _ _ _ _ => by rw [he]; exact hq.1 ..,
      fun _ _ _ _ => by rw [hi]; exact hq.2 ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square
