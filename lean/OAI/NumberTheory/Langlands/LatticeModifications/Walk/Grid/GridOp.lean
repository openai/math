module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.GridAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid.GridSlit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Matrix action for the pointer grid
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
open bipro NFlag

variable {Λ : Type} [CommRing Λ] {C : Ac} {W : C} (φ : Λ →+* Mor W W)
  {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X]

omit [DecidableEq I] in
lemma op_entry (M : Matrix I I Λ) (i j) :
    entry (op φ M) i j = φ (M i j) := entry_matrix ..

lemma op_diag (d : I → Λ) :
    op φ (Matrix.diagonal d) = bipro.map (fun i => φ (d i)) := by
  apply bipro.ext
  intro i j
  rw [op_entry]
  by_cases h : i = j
  · subst j; simp
  · rw [entry_map_ne _ h]; simp [h]

def action : Matrix I I Λ →+* Mor (copies I W) (copies I W) where
  toFun := op φ
  map_zero' := bipro.ext fun i j => by simp [op_entry]
  map_add' _ _ := bipro.ext fun i j => by simp [op_entry]
  map_one' := by
    rw [Mor.one_def]
    apply bipro.ext
    intro i j
    rw [op_entry]
    by_cases h : i = j
    · subst j; simp [Mor.one_def]
    · rw [entry_aid_ne _ h]; simp [h]
  map_mul' _ _ := by
    rw [Mor.mul_def]
    exact bipro.ext fun i j => by simp [Matrix.mul_apply, op_entry, entry_seq, Mor.mul_def]

def actionIso (M : (Matrix I I Λ)ˣ) : IsoA (copies I W) (copies I W) where
  hom := action φ M
  inv := action φ (M⁻¹ : (Matrix I I Λ)ˣ)
  hom_inv := by rw [← Mor.mul_def, ← map_mul, Units.inv_mul, map_one, Mor.one_def]
  inv_hom := by rw [← Mor.mul_def, ← map_mul, Units.mul_inv, map_one, Mor.one_def]

variable [Abel C]

lemma op_pack (e : X ≃ I × J) (M : Matrix I I Λ) (x : El (copies X W)) :
    (copies.packProd W e).inv (action φ (amp e M) x) =
    matrix (fun i j => bipro.map (fun _ => φ (M i j))) ((copies.packProd W e).inv x) := by
  obtain ⟨z,rfl⟩ : ∃ z, tuple z = x := ⟨_,tuple_eta x⟩
  change (copies.packProd W e).inv (op φ (amp e M) (tuple z)) = _
  rw [op, matrix_tuple, copies.packProd_inv_tuple, copies.packProd_inv_tuple, matrix_tuple, tuple_inj]
  ext i
  refine el_ext fun j => ?_
  simp only [proj_tuple, Mor.map_sum, map_tuple]
  rw [← e.symm.sum_comp (fun k => φ ((amp e M) (e.symm (i,j)) k) (z k)),
    Fintype.sum_prod_type]
  simp only [amp_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    rw [ite_eq_right (Ne.symm h), _root_.map_zero, Mor.zero_apply]
  · simp

lemma invariant_tile {n} (Z : NFlag n (Sb (copies J W))) (hz : Invariant φ Z)
    (e : X ≃ I × J) (M : Matrix I I Λ) (k) :
    (action φ (amp e M)).Sends ((Z.tile e).ge k) ((Z.tile e).ge k) := by
  intro x
  rw [ge_tile, Sb.tile, Sb.packProd, (copies.packProd W e).mem_sub,
    (copies.packProd W e).mem_sub, op_pack]
  have h : (matrix (fun i j => bipro.map (fun _ => φ (M i j)))).Sends
      (Sb.prodPi (fun _ => Z.ge k)) (Sb.prodPi (fun _ => Z.ge k)) := by
    rw [sends_iff_entry]
    intro i j
    rw [entry_matrix]
    exact hz (M i j) k
  exact fun hx => h hx

omit [Abel C] [DecidableEq J] in
lemma op_qconst [QLinear C] [Algebra ℚ Λ] (q : ℚ) :
    bipro.map (fun _ : J => φ (algebraMap ℚ Λ q)) = q • aid (copies J W) := by
  apply bipro.ext
  intro i j
  rw [entry_qsmul]
  by_cases h : i = j
  · subst j
    rw [entry_map, entry_aid, Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one, Mor.one_def]
  · rw [entry_map_ne _ h, entry_aid_ne _ h, smul_zero]

lemma scalar_pack [QLinear C] [Algebra ℚ Λ]
    (e : X ≃ I × J) (M : Matrix I I ℚ) (x : El (copies X W)) :
    (copies.packProd W e).inv
        (action φ (amp e (M.map (algebraMap ℚ Λ))) x) =
      scalar (copies J W) M ((copies.packProd W e).inv x) := by
  rw [op_pack]
  simp only [Matrix.map_apply, op_qconst]
  rfl

namespace PolyBasis

variable {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
    {s : Y → Λˣ} {d t : ℕ}
    (B : PolyBasis K s d t)
    (R : Type) [Fintype R] [DecidableEq R]

omit [Abel C] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid.shift_eq :
    (shift (R:=R) φ s).hom = action φ (Matrix.diagonal (fun x => (s x.1 : Λ))) :=
  (op_diag ..).symm

-- φ was introduced before B, so specify argument order.
def rail (B : PolyBasis K s d t) (R : Type) [Fintype R] [DecidableEq R] (φ : Λ →+* Mor W W) :
    Rail Λ (shift (R:=R) φ s) d where
  deg := (action φ).comp (B.deg R)
  step i hi := by
    rw [shift_eq]
    simp only [RingHom.comp_apply, ← map_mul (action φ), B.deg_step R i hi]

variable {R} (e : K × R ≃ I)

include e in
lemma slit_of_motion [Measured C] {h} (hd : d = 2*h)
    {n a D : ℕ}
    {F : NFlag n (Sb (copies (Y × R) W))}
    {Z : NFlag n (Sb (copies R W))}
    (inv : Invariant φ F) (hz : Invariant φ Z)
    (dropLoss : Loss (op φ (B.deg R (dropDeg Λ d h))) F F a)
    (fwd : Loss (aid _) F (Z.replicate Y) D)
    (bwd : Loss (aid _) (Z.replicate Y) F D)
    (motion : ∀ H, Loss (aid _) H (Z.replicate Y) D → Loss (aid _) (Z.replicate Y) H D →
      (∀ M k, Loss (op φ (B.outer e M)) F F k → Loss (op φ (B.outer e M)) H H k) →
      ∃ (σ : IsoA (copies (Y × R) W) _) (g : Y → Λ),
        σ.hom = op φ (Matrix.diagonal (fun x => g x.1)) ∧
        2 * (a+100:ℝ) * len C (copies (Y × R) W) ≤ H.d1 (H.along σ)) :
    SlitAt (shift φ s).sub usualRank F.state h t ((B.rail R φ).band h) (a:ℤ) := by
  refine (B.rail R φ).slit hd
    (fun i => action φ (B.pin R i)) (fun r => action φ (Matrix.diagonal (fun _ => r)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ dropLoss fwd bwd ?_ ?_ ?_
  · intro i; rw [← map_mul, pin_idem]
  · exact fun i j => (B.pin_comm_diagonal R j _).map (action φ)
  · rw [← map_sum, pin_sum, map_one]
  · intro i; rw [shift_eq]; exact (B.pin_comm_diagonal R i _).map _
  · exact fun r i => (B.pin_comm_diagonal R i _).map _
  · intro r
    rw [shift_eq]
    apply Commute.map
    exact (diagonal_commute (fun _ _ _ => rfl)).symm
  · intro r
    change Loss (op _ _) _ _ _
    rw [op_diag]
    exact inv r
  · intro k i
    rw [pin_wide]
    exact invariant_tile φ Z hz (Equiv.refl _) _ k
  · intro k M
    exact invariant_tile φ Z hz (Equiv.refl _) (B.degY M) k
  · intro H fw bw loss
    obtain ⟨σ,g,diag,big⟩ := motion H fw bw fun M =>
      loss (action φ (B.outer e M))
        (fun i => (B.outer_pin _ M i).map _)
        (fun N => (B.outer_deg _ M N).map _)
    refine ⟨σ,big,fun i => ?_⟩
    obtain ⟨c,hc⟩ := B.pin_interp R g i
    refine ⟨c,?_⟩
    rw [diag, shift_eq]
    have p := congrArg (action φ) hc
    simp only [map_mul, map_sum, map_pow] at p
    exact p

/-- From original value coordinates to layout. -/
def toOuter :
    IsoA (copies (Y × R) W) (copies I (copies (Fin d × Fin B.n) W)) :=
  (actionIso φ (B.unit R)).symm.trans (copies.packProd W (B.layout e)).symm

lemma toOuter_gate [Algebra ℚ Λ] [QLinear C] (M : Matrix I I ℚ) (x : El (copies (Y × R) W)) :
    (B.toOuter φ e).hom (op φ (B.outer e (M.map (algebraMap ℚ Λ))) x) =
      scalar (copies (Fin d × Fin B.n) W) M ((B.toOuter φ e).hom x) := by
  let v := B.unit R
  let g := B.outer e (M.map (algebraMap ℚ Λ))
  let g₀ := amp (B.layout e) (M.map (algebraMap ℚ Λ))
  have mat : (v⁻¹).val * g = g₀ * (v⁻¹).val := by
    change (v⁻¹).val * (v.val * g₀ * (v⁻¹).val) = _
    rw [mul_assoc (v : Matrix (Y × R) (Y × R) Λ), Units.inv_mul_cancel_left]
  have tap (x) : (B.toOuter φ e).hom x =
      (copies.packProd W (B.layout e)).inv (action φ (v⁻¹).val x) :=
    Mor.seq_apply ..
  rw [tap, tap]
  change (copies.packProd W (B.layout e)).inv (action φ _ (action φ g x)) = _
  rw [← Mor.mul_apply, ← map_mul, mat, map_mul, Mor.mul_apply]
  exact scalar_pack ..

lemma toOuterLoss [Algebra ℚ Λ] [QLinear C] {n}
    (F : NFlag n (Sb (copies (Y × R) W))) {M : Matrix I I ℚ} {k}
    (h : Loss (op φ (B.outer e (M.map (algebraMap ℚ Λ)))) F F k) :
    (F.along (B.toOuter φ e)).MatLoss M k := by
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨_,h i hx, B.toOuter_gate φ e M x⟩

omit [DecidableEq I] in
lemma toOuter_ref {n} (Z : NFlag n (Sb (copies R W))) (hz : Invariant φ Z) (k) :
    ((Z.replicate Y).along (B.toOuter φ e)).ge k =
      ((Z.ge k).replicate Y).group (B.layout e) := by
  let U := (Z.replicate Y).ge k
  let v := actionIso φ (B.unit R)
  have vp : v.sub U ≤ U :=
    (Mor.sends_iff_push.mp (invariant_tile φ Z hz (Equiv.refl (Y×R)) B.V.val k) :)
  have vm : v.symm.sub U ≤ U :=
    (Mor.sends_iff_push.mp (invariant_tile φ Z hz (Equiv.refl (Y×R)) (B.V⁻¹).val k) :)
  have eq : v.symm.sub U = U := by
    refine le_antisymm vm (le_trans ?_ (v.symm.sub.monotone vp))
    change U ≤ v.inv.push (v.hom.push U)
    rw [← Mor.seq_push, v.hom_inv, Mor.aid_push]
  change (v.symm.trans (copies.packProd W (B.layout e)).symm).sub U = _
  rw [IsoA.trans_sub, eq]
  rfl

end PolyBasis
end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
