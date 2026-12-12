module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Operations
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCross
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.MixedTate.Andre.NFixedTop
import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
import OAI.NumberTheory.Transcendence.Geo.Betti.CrossFlip

/-!
# Building blocks for André motives

Künneth and PD: basis results, component projections, tensor
and dual compatibilities.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups


open SP SP.Back
open scoped TensorProduct

variable [Kit] {X Y : SP} {i j k : ℤ} {n m p : Type}

section Kunneth

variable {R : Type} [Field R]

private lemma decomposed (X Y : SP) (R : Type) [Field R] (k : ℤ) :
    ∃ e : Cx.GrTensor R (cohom R X.pt) (cohom R Y.pt) k ≃ₗ[R] (X.prod Y).H R k,
      ∀ ⦃i j : ℤ⦄ (h : i+j=k) (x : X.H R i) (y : Y.H R j),
        e (Cx.GrTensor.mk R h x y) = box h x y := by
  let m := (Kit.finite X).kunneth (Y := Y.pt) R
  let f : cohom R (X.pt × Y.pt) k →ₗ[R] (X.prod Y).H R k :=
    pullH R (((X.fst Y).an qc).prodMk ((X.snd Y).an qc)) k
  have hf : Bijective f :=
    pull_qiso_equiv (SFT.prodPtHomeo X.alg Y.alg qc).toHomotopyEquiv k
  refine ⟨(m.equiv k).trans (LinearEquiv.ofBijective f hf), fun i j h x y => ?_⟩
  rw [LinearEquiv.trans_apply, m.equiv_mk]
  exact prodMk_extCupH h x y _ _

private lemma product_basis {u v : ℤ → Type}
    (a : ∀ i, Basis (u i) R (X.H R i))
    (b : ∀ i, Basis (v i) R (Y.H R i)) (k : ℤ) :
    ∃ c : Basis (Σ i, u i × v (k-i)) R ((X.prod Y).H R k),
      ∀ i x y, c ⟨i, x, y⟩ = external X Y (by omega) (a i x) (b (k-i) y) := by
  obtain ⟨e,he⟩ := decomposed X Y R k
  refine ⟨(Cx.GrTensor.basis a b k).map e, fun i x y => ?_⟩
  rw [Basis.map_apply, Cx.GrTensor.basis_apply]
  exact he (by omega) (a i x) (b (k-i) y)

private lemma component (X Y : SP) (R : Type) [Field R] (k i : ℤ) :
    ∃ p : Module.End R ((X.prod Y).H R k),
      ∀ ⦃a b : ℤ⦄ (h : a+b=k) (x : X.H R a) (y : Y.H R b),
        p (box h x y) = if i=a then box h x y else 0 := by
  obtain ⟨e,he⟩ := decomposed X Y R k
  refine ⟨e.toLinearMap ∘ₗ
      Cx.GrTensor.map (fun a => if i=a then LinearMap.id else 0)
        (fun _ => LinearMap.id) k ∘ₗ
      e.symm.toLinearMap,
    fun a b h x y => ?_⟩
  rw [← he]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Cx.GrTensor.map_mk, LinearMap.id_apply]
  split <;> simp

theorem PreservesComponents.assemblyStep (fc : FixedCriterion) : PreservesComponents := by
  intro X Y k i
  obtain ⟨p,hp⟩ := component X Y ℚ k i
  obtain ⟨p',hp'⟩ := component X Y ℂ k i
  have comp (z) : cx (p z) = p' (cx z) := by
    induction z using box_ind with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | box a b h x y =>
      have e : cx (box h x y) = box h (cx x) (cx y) := by
        rw [box_eq, cx_cup, cx_pb, cx_pb]; rfl
      rw [hp, e, hp']
      split
      · exact e
      · rw [map_zero]
  refine ⟨p, hp, fun x hx => (fc _ _ _).mpr fun g hg => ?_⟩
  have eq (z) : g.act (X.prod Y) k (p' z) = p' (g.act (X.prod Y) k z) := by
    induction z using box_ind with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | box a b h x y =>
      have e : g.act (X.prod Y) k (box h x y) = box h (g.act X a x) (g.act Y b y) := by
        rw [box_eq, pb, pb, g.cup, g.pull _ X, g.pull _ Y]; rfl
      rw [hp', e, hp']
      split
      · exact e
      · rw [map_zero]
  change g.act _ _ (cx (p x)) = cx (p x)
  rw [comp, eq]
  congr 1
  exact (fc _ _ _).mp hx g hg

lemma Frame.cross_inj [Fintype n] [Fintype m] [Fintype p]
    (r : Frame X i n) (s : Frame Y j m) (b : Frame (X.prod Y) k p)
    (h : i + j = k) :
    Injective (r.crossMap s b h).mulVec := by
  let e := (vecTensorEquiv n m ℂ).symm.trans (TensorProduct.congr r.decode s.decode)
  have eq (v) : TensorProduct.lift (box (X := X) (Y := Y) h) (e v) =
      b.decode (r.crossMap s b h *ᵥ v) := by
    induction v using vecTensor_induction with
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, mulVec_add, map_add]
    | tmul =>
      rw [Frame.decode_cross, LinearEquiv.trans_apply, vecTensorEquiv_symm_vecTensor,
        TensorProduct.congr_tmul, TensorProduct.lift.tmul]
      rfl
  intro a b hab
  apply e.injective
  apply box_injective h
  rw [eq, eq, hab]

end Kunneth

namespace Frame

section

variable [Cell.Frames.Existence] [FrameFacts]

omit [Kit] in
lemma of_basis (b : Basis n ℚ (X.H ℚ i)) : ∃ r : Frame X i n, r.basis = b := by
  obtain ⟨r,hr⟩ := FrameFacts.extend (X := X)
    (Cell.Frames.ofB (b.map (Cell.singleB qc ℚ i X.alg).symm))
  refine ⟨r, ?_⟩
  ext
  rw [basis, hr, Basis.map_apply]
  change Cell.singleB qc ℚ i X.alg ((b.map _) _) = _
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]

lemma dual_exists [Fintype n] [DecidableEq n]
    (r : Frame X i n) (h : i + j = 2 * X.dim)
    {ω : X.H ℚ (2 * X.dim)} (hω : ω ≠ 0) :
    ∃ b : Frame X j n, r.DualTo b h ω := by
  have := finiteQ X j
  let e := (Module.evalEquiv ℚ _).trans (pd X h).dualMap
  let s := LinearEquiv.smulOfNeZero ℚ (Dual ℚ (X.H ℚ i)) (tr X ω)
    ((map_ne_zero_iff _ (tr X).injective).mpr hω)
  obtain ⟨b,hb⟩ := of_basis (r.basis.dualBasis.map (s.trans e.symm))
  refine ⟨b, hω, fun a c => (tr X).injective ?_⟩
  change e (b.basis c) (r.basis a) = _
  rw [hb, Basis.map_apply, LinearEquiv.trans_apply (e₁₂ := s), e.apply_symm_apply]
  rw [LinearEquiv.smulOfNeZero_apply, LinearMap.smul_apply, Basis.dualBasis_apply_self]
  split <;> simp

end

variable [Fintype n]

lemma one_bijective (r : Frame X 0 n) : Bijective r.oneMap.mulVec := by
  have := Kit.path X
  constructor
  · intro x y e
    ext ⟨⟩
    apply (constEquiv X.pt ℂ ℂ).injective
    exact (r.decode_one x).symm.trans ((congrArg r.decode e).trans (r.decode_one y))
  · intro x
    obtain ⟨a,h⟩ := (constEquiv X.pt ℂ ℂ).surjective (r.decode x)
    exact ⟨fun _ => a, r.decode.injective ((decode_one ..).trans h)⟩

variable [DecidableEq n] {r : Frame X i n} {b : Frame X j n}
  {h : i + j = 2 * X.dim} {ω : X.H ℚ (2 * X.dim)}

omit [Kit] [Fintype n] in
lemma DualTo.cup_basis (d : r.DualTo b h ω) (a c : n) :
    cupH h (r.c a) (b.c c) = if a = c then cx ω else 0 := by
  rw [← extend_basis, ← extend_basis, ← extendH_cupH, d.2]
  split
  · rfl
  · exact map_zero _

omit [Kit] in
lemma DualTo.cup (d : r.DualTo b h ω) (v w) :
    cupH h (r.decode v) (b.decode w) = (v ⬝ᵥ w) • cx ω := by
  rw [decode_apply, map_sum, LinearMap.sum_apply, decode_apply]
  simp only [map_smul, LinearMap.smul_apply, map_sum, d.cup_basis]
  simp [dotProduct, Finset.sum_smul, mul_smul]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

omit [Kit] in
lemma DualTo.dual [Access] (d : r.DualTo b h ω) (t : ℤ)
    (fixed : ∀ g : Op, g.chi = 1 → g.act X _ (cx ω) = cx ω) :
    (r.piece t).dual.IsHom (b.piece (X.dim - t)) 1 := by
  apply hom_of_read (r.read_piece _).dual (b.read_piece _) isRationalPoint_one
  intro g
  rw [Matrix.one_mul, Matrix.mul_one, RSys.dual_T]
  have ne : cx ω ≠ 0 := (map_ne_zero_iff _ (cx_inj X _)).mpr d.1
  have eq (x y) :
      ((r.piece t).T g).val *ᵥ x ⬝ᵥ ((b.piece (X.dim - t)).T g).val *ᵥ y = x ⬝ᵥ y := by
    apply smul_left_injective ℂ ne
    dsimp only
    rw [← d.cup, decode_T, decode_T, map_smul (cupH h), LinearMap.smul_apply, map_smul,
      ← g.cup, d.cup, map_smul, ← mul_smul, ← zpow_add₀ g.chi.ne_zero,
      add_sub_cancel, smul_comm, Op.from_unscaled rfl fixed g]
  refine Matrix.mulVec_injective (funext fun y => funext fun a => ?_)
  obtain ⟨x,hx⟩ := (glLinear ((r.piece t).T g)).surjective (Pi.single a 1)
  rw [glLinear_apply] at hx
  specialize eq x y
  rw [dotProduct_comm x y, ← dotProduct_glDual_mulVec ((r.piece t).T g) y x, hx] at eq
  simpa using eq.symm

end Frame

theorem Blocks.assemblyStep [Cell.Frames.Existence] [FrameFacts] [Access] : Blocks where
  of_basis := Frame.of_basis
  trace := trace_exists
  range X i h := h.elim (low X ℚ i) (highQ X)
  product_basis := Andre.product_basis
  pd := Frame.dual_exists
  pull := Frame.pull_hom
  cup := Frame.cup_hom
  cross r s b h t u := ⟨r.cross_hom s b h t u, r.cross_inj s b h⟩
  one r := ⟨r.one_hom, r.one_bijective⟩
  dual d t := d.dual t (fun g hg => g.top_fixed_of_chi_one hg _ _)

end OAI.NumberTheory.Transcendence.MixedTate.Andre
