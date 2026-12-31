module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back
public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.DiffusePencil
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.ArithmeticGeometry.Langlands.FreshAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Background products and fresh parameters
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}

variable {b : Back L ι} {X Y Z : L.Spool}
variable {C D : Type} [CommRing C] [Algebra B.k C] [CommRing D] [Algebra B.k D]
variable {ρ : ι → C →ₐ[B.k] X.End} {σ : ι → D →ₐ[B.k] Y.End}

open Algebra.TensorProduct in
open scoped TensorProduct in
public lemma Paints.product (h : b.Paints X ρ) (k : b.Paints Y σ) (hb : b.Valid) :
    ∃ (A : CommAlgCat.{0} B.k) (τ : ι → A →ₐ[B.k] (X.tensor Y).End)
      (f : C →ₐ[B.k] A) (g : D →ₐ[B.k] A),
      b.Paints (X.tensor Y) τ ∧ (∀ i c, τ i (f c) = X.wr Y (ρ i c)) ∧
        (∀ i d, τ i (g d) = X.wl Y (σ i d)) := by
  let p := (h.wr hb Y).action
  let q := (k.wl hb X).action
  have hc : ∀ c d, Commute (p c) (q d) :=
    fun _ _ => Subtype.ext (funext fun _ => KEnd.commute ..)
  let τ := lift p q hc
  refine ⟨.of _ (C ⊗[B.k] D), fun i => (b.eval _ i).comp τ, includeLeft, includeRight,
    fun c => (τ c).property, ?_, ?_⟩
  · exact fun i c => congrArg (b.eval _ i) (DFunLike.congr_fun (lift_comp_includeLeft p q hc) c)
  · exact fun i d => congrArg (b.eval _ i) (DFunLike.congr_fun (lift_comp_includeRight p q hc) d)

public lemma Paints.fresh [HaveDiffuse] (h : b.Paints X ρ) (hb : b.Valid)
    {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse) :
    ∃ (A : CommAlgCat.{0} B.k) (τ : ι → A →ₐ[B.k] (X.tensor Z).End)
      (f : C →ₐ[B.k] A) (z : A),
      b.Paints (X.tensor Z) τ ∧ Trop.FreshParam f.toRingHom z ∧
      (∀ i c, τ i (f c) = X.wr Z (ρ i c)) ∧
      (∀ i, KEnd.hom (τ i z) = X.gen ◁ₐ L.H.gen.map t) := by
  let z : Z.End := KEnd.hom.symm (L.H.gen.map t)
  have hz : (fun _ => z) ∈ b.alg Z :=
    hb.const (Z.h.strict_map _ _)
  let s : b.alg (X.tensor Z) := ⟨_, hb.wl hz X⟩
  obtain ⟨A, g, f, z', hf, hz', he⟩ := strict_enclose_fresh (X := X.h) ht
    (fun i => KEnd.hom.toRingHom.comp (ρ i).toRingHom)
    (h.strict hb)
    (fun i => KEnd.hom.toRingHom.comp (b.eval (X.tensor Z) i).toRingHom)
    (fun e => Subtype.ext (funext fun i => KEnd.ext (e i)))
    hb.unit
    (h.wr hb Z).action (fun _ _ => rfl)
    s (fun _ => rfl)
  exact ⟨A, fun i => (b.eval _ i).comp g, f, z', fun a => (g a).property, he,
    fun i c => congrArg (b.eval _ i) (hf c),
    fun i => congrArg (KEnd.hom ∘ (b.eval _ i)) hz'⟩

lemma conj_apply_eq (X Y : L.Spool) (e : IsoA X.gen Y.gen) (x) (y)
    (h : KEnd.hom x ≫ₐ e.hom = e.hom ≫ₐ KEnd.hom y) : X.conj Y e x = y := by
  apply KEnd.ext
  change e.inv ≫ₐ KEnd.hom x ≫ₐ e.hom = _
  rw [h, IsoA.inv_hom_seq]

open ED

public theorem Paints.product_frame [HaveDiffuse] [Division] [Framed.ProductLaw]
    [Algebra K0 B.k]
    (h : b.Paints X ρ) (k : b.Paints Y σ) (hb : b.Valid)
    {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse)
    {d e} [Fintype d] [Fintype e] (p : Framed B.k d C) (q : Framed B.k e D) :
    ∃ (A : CommAlgCat.{0} B.k) (τ : ι → A →ₐ[B.k] (X.tensor (Y.tensor Z)).End)
      (f : C →ₐ[B.k] A) (g : D →ₐ[B.k] A) (j : Framed B.k (d ⊕ e) A),
      j.Splits (p.map f) (q.map g) ∧ b.Paints _ τ ∧
      (∀ i c, τ i (f c) = X.wr _ (ρ i c)) ∧
      (∀ i d, τ i (g d) = X.wl _ (Y.wr _ (σ i d))) := by
  obtain ⟨E, τ, f, g, hτ, hf, hg⟩ := h.product k hb
  obtain ⟨A, τ', a, z, hτ', hz, ha, _⟩ := hτ.fresh hb (Z := Z) ht
  obtain ⟨j, hj⟩ := Framed.ProductLaw.exists_product (p.map f) (q.map g) a hz
  let c := ((X.tensor Y).tensor Z).conj (X.tensor (Y.tensor Z)) (tAssoc X.gen Y.gen Z.gen)
  refine ⟨A, fun i => c.comp (τ' i), a.comp f, a.comp g, j, hj, ?_, ?_, ?_⟩
  · exact fun x => hb.conj (hτ' x) _ (X.h.strictIso_tAssoc Y.h Z.h)
  · intro i x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ha, hf]
    apply conj_apply_eq
    exact tAssoc_nat₁ ..
  · intro i x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ha, hg]
    apply conj_apply_eq
    exact tAssoc_nat₂ ..

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back
