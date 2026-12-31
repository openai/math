module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back.Paint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Shade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridBack
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Dress

/-!
# Colors and ribbons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
open scoped BenchKit
open Wires.Denoms


open Align
variable {ι : Type} (r : RayGrid L.ground (context L n) ι)
variable {f g : Poses L n → X.End}
variable {C : Type} [CommRing C] [Algebra B.k C]

section
omit [Division] [Algebra K0 B.k]

omit [L.Running] in
lemma Shade.eq_of_ray (h : Shade f) (k : Shade g)
    (e : ∀ i, f (r.pose i) = g (r.pose i)) (p) : f p = g p :=
  KEnd.ext (X.send_injective X
    (congrFun (Rig.ray_ext r h k (fun i => congrArg _ (e i))) p))

lemma Shade.ray (h : Shade f) :
    (fun i => f (r.pose i)) ∈ (gridBack L.denoms r).alg X :=
  (mem_gridBack ..).mpr ⟨_,h,fun _ => rfl⟩

lemma ray_shade {a : ι → X.End} (h : a ∈ (gridBack L.denoms r).alg X) :
    ∃ b, Shade b ∧ ∀ i, b (r.pose i) = a i := by
  obtain ⟨u,hu,he⟩ := (mem_gridBack ..).mp h
  let b : Poses L n → X.End := fun p => X.recv X (u p)
  have t (p) : X.send X (KEnd.hom (b p)) = u p :=
    X.send_recv X (hu.covariant.strict p).rat
  refine ⟨b,hu.congr (fun p => (t p).symm),fun i => ?_⟩
  exact KEnd.ext (X.send_injective X ((t _).trans (he i)))


lemma Color.ray {ρ : Poses L n → C →ₐ[B.k] X.End} (h : Color ρ) :
    (gridBack L.denoms r).Paints X (ρ ∘ r.pose) :=
  fun x => (h x).ray r

lemma ray_color {τ : ι → C →ₐ[B.k] X.End} (h : (gridBack L.denoms r).Paints X τ) :
    ∃ ρ, Color ρ ∧ ∀ i x, ρ (r.pose i) x = τ i x := by
  choose a ha e using fun x => ray_shade r (h x)
  have scalar (p c) : a (algebraMap _ _ c) p = algebraMap B.k X.End c :=
    (ha _).eq_of_ray r (Shade.scalar (Rig.ray_pos r) c)
      (fun i => (e _ i).trans ((τ i).commutes _)) p
  let ρ (p : Poses L n) : C →ₐ[B.k] X.End := {
    toFun x := a x p
    commutes' := scalar p
    map_one' := by simpa using scalar p 1
    map_zero' := by simpa using scalar p 0
    map_add' x y := (ha _).eq_of_ray r ((ha x).add (ha y))
      (fun i => by rw [Pi.add_apply,e,e,e,map_add]) p
    map_mul' x y := (ha _).eq_of_ray r ((ha x).mul (ha y))
      (fun i => by rw [Pi.mul_apply,e,e,e,map_mul]) p }
  exact ⟨ρ,ha,fun _ _ => e ..⟩


def rayGrid (L : T.Level) (i : Fin n) :
    RayGrid L.ground (context L n) (Poses L n) where
  pose p j := p j * (p i)⁻¹
  covers p := ⟨p,p i,funext fun _ => (inv_mul_cancel_right _ _).symm⟩
  normal := ⟨Context.coord _ i,fun _ => (Context.eval_coord ..).trans (mul_inv_cancel _)⟩


end

variable [HaveDiffuse]
variable {ρ : Poses L n → C →ₐ[B.k] X.End}

omit [Division] [Algebra K0 B.k] in
lemma Color.fresh (h : Color ρ) (hn : 0 < n)
    {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse) :
    ∃ (A : CommAlgCat.{0} B.k) (τ : Poses L n → A →ₐ[B.k] (X.tensor Z).End)
      (f : C →ₐ[B.k] A) (z : A),
      Color τ ∧ Trop.FreshParam f.toRingHom z ∧
      (∀ i c, τ i (f c) = X.wr Z (ρ i c)) ∧
      (∀ i, KEnd.hom (τ i z) = X.gen ◁ₐ L.H.gen.map t) := by
  let r := rayGrid L ⟨0,hn⟩
  obtain ⟨_,_,f,z,hτ,hz,hf,he⟩ := (h.ray r).fresh valid_gridBack (Z := Z) ht
  obtain ⟨τ,hτ,e⟩ := ray_color r hτ
  refine ⟨_,τ,f,z,hτ,hz,fun p c => ?_,fun p => ?_⟩
  · exact (hτ _).eq_of_ray r ((h c).wr Z) (fun i => (e ..).trans (hf i c)) p
  · rw [(hτ z).eq_of_ray r ((Shade.morph hn t).wl X)
      (fun i => (e ..).trans (KEnd.ext (he i))) p]; rfl

variable {D : Type} [CommRing D] [Algebra B.k D] [Framed.ProductLaw]

theorem Color.product_frame (h : Color ρ) (hn : 0 < n)
    {σ : Poses L n → D →ₐ[B.k] Y.End} (k : Color σ)
    {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse)
    (p : Framed B.k d C) (q : Framed B.k e D) :
    ∃ (A : CommAlgCat.{0} B.k) (τ : Poses L n → A →ₐ[B.k] (X.tensor (Y.tensor Z)).End)
      (f : C →ₐ[B.k] A) (g : D →ₐ[B.k] A) (j : Framed B.k (d ⊕ e) A),
      j.Splits (p.map f) (q.map g) ∧ Color τ ∧
      (∀ i c, τ i (f c) = X.wr _ (ρ i c)) ∧
      (∀ i x, τ i (g x) = X.wl _ (Y.wr _ (σ i x))) := by
  let r := rayGrid L ⟨0,hn⟩
  obtain ⟨_,_,f,g,_,hj,hτ,hf,hg⟩ :=
    (h.ray r).product_frame (k.ray r) valid_gridBack (Z := Z) ht p q
  obtain ⟨τ,hτ,e⟩ := ray_color r hτ
  exact ⟨_,τ,f,g,_,hj,hτ,
    fun u c => (hτ _).eq_of_ray r ((h c).wr _) (fun i => (e ..).trans (hf i c)) u,
    fun u x => (hτ _).eq_of_ray r (((k x).wr _).wl _) (fun i => (e ..).trans (hg i x)) u⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
