module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Glaze
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Turn

/-!
# Frobenius seam and root action
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Witt OAI.NumberTheory.Langlands.Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing Index Play Digit Digit Costume

variable [Theory] [WittData] {p : ℕ} [Fact p.Prime] {I : Type}

open Studio Matrix
open scoped Matrix.Norms.Elementwise

variable [Fintype I] [DecidableEq I]
variable {n : ℕ} {t : Taper} {a : Aim} {v : ℝ} {c : I → Shade}
variable {M N : Change I (Bath p (a.collar t))}

variable {b : Aim}

omit [Theory] [WittData] in
lemma fits_apron (w : Apron) (h : b.s = p * a.s) :
    Region.Fits ((p:ℝ) ^ (1:ℤ)) (a.apron w).region (b.apron w).region := by
  refine ⟨fun r hr => ?_, fun g => ((b.apron w).free g).elim⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have e := (b.apron w).inv hr
  change b.s * (1 - w.γ) ≤ _ ∧ _ ≤ b.s * (1 + w.γ) at e
  rw [h, mul_assoc, mul_assoc] at e
  have k : r⁻¹ / p ∈ a.apron w :=
    ⟨(le_div_iff₀' hp).mpr e.1, (div_le_iff₀' hp).mpr e.2⟩
  simpa [div_eq_mul_inv, mul_comm] using (a.apron w).reg k

omit [Theory] [WittData] in
private lemma dense_iff {X Y : Type} [TopologicalSpace Y] {f : X → Y} (d : DenseRange f)
    {U V : Set Y} (a : IsOpen U) (b : IsClosed U) (c : IsOpen V) (e : IsClosed V)
    (h : ∀ x, f x ∈ U ↔ f x ∈ V) (y : Y) : y ∈ U ↔ y ∈ V :=
  ⟨fun k => via_dense d a e (fun x => (h x).mp) k,
   fun k => via_dense d c b (fun x => (h x).mpr) k⟩

/-- φ transports spindle conditions exactly, checked on the raw core. -/
lemma phi_cord (h : b.s = p * a.s) (u : Shade) (z : Bath p (a.collar t)) :
    B.phi p _ 1 (fits_apron _ h) z ∈ cord p n t b 0 u ↔ z ∈ cord p n t a 0 u := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have c : Continuous (B.phi p (Fiber p) 1 (fits_apron t.toApron h)) := B.continuous_phi
  refine dense_iff (dense_load p _) (cord.isOpen.preimage c) (cord.closed.preimage c)
    cord.isOpen cord.closed ?_ z
  intro x
  rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, load_mem_cord,
    load_eq, B.phi_ofBounded, ←load_eq, load_mem_cord]
  unfold Fine
  apply forall_congr'
  intro j
  erw [Bounded.digit_transport, zpow_one]
  change ‖x.digit j ^ p‖ ≤ _ ↔ _
  rw [norm_pow, ←Real.rpow_natCast]
  unfold tension
  rw [h, mul_assoc, add_zero, add_zero, mul_comm (p:ℝ), prad_mul,
    Real.rpow_le_rpow_iff (norm_nonneg _) (pRad_nonneg ..) hp]

variable {P : Change I (Bath p (b.collar t))}

set_option backward.isDefEq.respectTransparency.types false in
lemma phi_inlay (h : b.s = p * a.s)
    (e : cross (B.phi p _ 1 (fits_apron _ h)) M = P) (x : I → A p) :
    inlay _ (fun i => boxPhi p 1 (x i)) ∈ turned n 0 c P ↔ inlay _ x ∈ turned n 0 c M := by
  rw [turned, turned, mem_roll, mem_roll, mem_canvas, mem_canvas]
  apply forall_congr'
  intro i
  rw [←phi_cord h (c i) ((M⁻¹.val *ᵥ inlay _ x) i), ←e, cross_inv_val]
  have k (j) : B.phi p _ 1 (fits_apron t.toApron h) (inlay _ x j) =
      inlay _ (fun i => boxPhi p 1 (x i)) j := by
    rw [boxPhi_eq]
    exact B.phi_ofWitt _
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, k, Aim.collar]

theorem sew [PeriodAPI] (h : b.s = p * a.s) (e : cross (B.phi p _ 1 (fits_apron _ h)) M = P) :
    echo n c P = frobRaw 1 (echo n c M) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, (fun i => boxPhi p 1 (y i)) = x :=
      ⟨fun i => (boxPhi p 1).symm (x i), by simp⟩
    rw [←mint_frob, locFrob_mem]
    exact mint_mem ((phi_inlay h e y).mp hx)
  · intro z g
    obtain ⟨w, rfl⟩ : ∃ w, locFrob 1 w = z :=
      ⟨locFrob (-1) z, by rw [←locFrob_add, add_neg_cancel, locFrob_zero]⟩
    obtain ⟨x, hx, rfl⟩ := locFrob_mem.mp g
    rw [mint_frob]
    exact mint_mem ((phi_inlay h e x).mpr hx)

/-! ### Integral approximations -/

set_option backward.isDefEq.respectTransparency.types false in
omit [DecidableEq I] in
lemma inlay_int (D : Matrix I I ℤ) (x : I → A p) :
    inlay (a.collar t) (D.map (Int.cast : ℤ → A p) *ᵥ x) =
      D.map (Int.cast : ℤ → Bath p (a.collar t)) *ᵥ inlay _ x := by
  ext
  simp [mulVec, dotProduct]

omit [DecidableEq I] in
lemma int_canvas (D : Matrix I I ℤ) {u} {x}
    (hx : inlay _ x ∈ canvas p n t a 0 (fun _ => u)) :
    inlay _ (D.map (Int.cast : ℤ → A p) *ᵥ x) ∈ canvas p n t a 0 (fun _ => u) := by
  rw [inlay_int, mem_canvas]
  intro i
  unfold mulVec dotProduct
  apply Submodule.sum_mem
  intro j _
  simp only [Matrix.map_apply, ←zsmul_eq_mul]
  exact (cord p n t a 0 u).toAddSubgroup.zsmul_mem (mem_canvas.mp hx j) _

/-- A turn near an integral matrix acts exactly as its residual action. -/
theorem echo_root (h : Safe M) (D : Matrix I I ℤ)
    (e : dist (D.map (Int.cast : ℤ → Bath p (a.collar t))) M.val ≤ pRad p (2 * t.D))
    (B : Dress p I)
    (k : ∀ i j, B.act n (Pi.single j 1) i = D i j) :
    echo n c M = twirl B (pot p n t c a.s) := by
  rw [dist_eq_norm] at e
  have test (x) (hx : inlay _ x ∈ canvas p n t a 0 (fun _ => 0)) :
      DA.loc p (B.act n).toAddMonoidHom (mint n x) ∈ echo n c M ↔
      inlay _ x ∈ canvas p n t a 0 c := by
    rw [←mint_mat n x D _ k]
    have sh : Shell n (canvas p n t a 0 (fun _ => 0)) (turned n 0 c M) :=
      (shell_canvas le_rfl).squeeze le_rfl (turned_lower h) (turned_upper h)
    refine Iff.trans ⟨sh.tight (int_canvas D hx), fun g => mint_mem g⟩ ?_
    have err := turned_lower (c:=c) h (error_lands e hx)
    rw [sub_mulVec] at err
    let m := M.val *ᵥ inlay (a.collar t) x
    have g := (turned n 0 c M).add_mem_iff_right (y:=m) err
    unfold m at g
    rw [sub_add_cancel] at g
    rw [inlay_int, g, turned, mem_roll, undo]
  rw [twirl, ←shadow_canvas]
  apply le_antisymm
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    let b := (B.act n).symm.toAddMonoidHom
    choose F hF using fun i j => ZMod.intCast_surjective (b (Pi.single j 1) i)
    let E := Matrix.of F
    let y := E.map (Int.cast : ℤ → A p) *ᵥ x
    have g : (B.act n).toAddMonoidHom.comp b = AddMonoidHom.id _ := by ext; simp [b]
    have r : DA.loc p (B.act n).toAddMonoidHom (mint n y) = mint n x := by
      rw [mint_mat n x E b (fun i j => (hF i j).symm), ←LinearMap.comp_apply,
        ←DA.loc_comp, g, DA.loc_id, LinearMap.id_apply]
    refine ⟨_, mint_mem ?_, r⟩
    rw [←test y (int_canvas E (turned_upper h hx)), r]
    exact mint_mem hx
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (test x (canvas_cold hx)).mpr hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
