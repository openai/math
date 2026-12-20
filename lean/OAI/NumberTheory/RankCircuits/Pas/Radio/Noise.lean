/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Basic
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Mantle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096


namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch
local notation "δ" => z.main.G.res (Q 1600)

structure Noise (u v : Radio z p) : Prop where
  left : Ringing u
  right : Ringing v
  mist : Mist δ (K.play T u • B.steam) (K.play T v • B.steam)

variable {B} {u v w q : Radio z p}

lemma Noise.refl (h : Ringing u) : B.Noise u u := ⟨h,h,Mist.refl _⟩

lemma Noise.symm (h : B.Noise u v) : B.Noise v u := ⟨h.right,h.left,h.mist.symm⟩

lemma Noise.trans (h : B.Noise u v) (g : B.Noise v w) : B.Noise u w :=
  ⟨h.left,g.right,h.mist.trans g.mist⟩

lemma Noise.mul (h : B.Noise u v) (g : B.Noise w q) : B.Noise (u*w) (v*q) := by
  refine ⟨h.left.mul g.left,h.right.mul g.right,?_⟩
  rw [K.play_mul T h.left g.left,K.play_mul T h.right g.right,mul_smul]
  refine (g.mist.smul _).trans ?_
  rw [← mul_smul,(K.play_comm T h.left g.right).eq,(K.play_comm T h.right g.right).eq,
    mul_smul,mul_smul]
  exact h.mist.smul _


lemma Noise.inv (h : B.Noise u v) : B.Noise u⁻¹ v⁻¹ := by
  have k := h.symm.mul (.refl (h.left.inv.mul h.right.inv))
  rw [show v * (u⁻¹ * v⁻¹) = (v*v⁻¹)*u⁻¹ by standardize; rw [mul_assoc,mul_comm u⁻¹],
    show u * (u⁻¹ * v⁻¹) = (u*u⁻¹)*v⁻¹ by standardize; rw [mul_assoc],
    h.right.cancel,h.left.cancel] at k
  simpa only [show ∀ x : Radio z p, 1*x=x by standardize; exact one_mul] using k


end Assembly.Cab.Boiler

namespace Pas
open scoped Radio
variable {z : Archive} {p : HPrime}

/-- Remove the baseline (frequency 0). -/
@[internal] def baseline (p) (a : Vibe z) : Radio z p :=
  ★(fun _ _ i _ => a i 0)

private lemma scalar_bundle {E} {J : EC.Job E} {S L : Type} [DecidableEq S] [Finite L]
    (A : Keys.Action J L) (x : S → J.K) :
    bundle (fun i => Keys.mat A (fun _ => x i)) = strand L (Matrix.diagonal x) := by
  classical
  let := Fintype.ofFinite L
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [bundle_apply, ← Keys.spec_mat]
  rw [show (fun _ : Keys.Board J => x (i,k).1) = (algebraMap _ _ (x i)) from rfl]
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  by_cases h : i=j <;> simp [strand_apply, Matrix.diagonal_apply,h]

lemma mantle_baseline (T : Torch z) {a} (h : Ringing (emit p a)) :
    Mantle (tuner T (baseline p a)) := by
  have f : HFinite (Rest z) := inferInstance
  standardize with f h
  classical
  refine ⟨fun _ => Matrix.diagonal (fun i => a i 0),?_,fun _ _ _ => rfl,fun _ _ => scalar_bundle ..⟩
  intro w i j
  dsimp only
  rw [Matrix.diagonal_apply]; split
  · exact (h w 1 i 0).le
  · simp

lemma ringing_baseline {a : Vibe z} (h : Ringing (emit p a)) : Ringing (baseline p a) := by
  standardize with h; exact fun v σ i _ => h v σ i 0

end Pas

namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch
local notation "δ" => z.main.G.res (Q 1600)

lemma noise_base {a} (h : Ringing (emit p a)) : B.Noise (baseline p a) 1 := by
  have r := ringing_baseline h
  refine ⟨r,.one,?_⟩
  rw [K.play_one,one_smul]
  exact (B.mantle_mist (mantle_baseline T h) (r.unit T K.test)).mono (by rtrop)

variable {B}

lemma Noise.trim {a v} (h : B.Noise (emit p a) v) :
    B.Noise (emit p a * (baseline p a)⁻¹) v := by
  have k := h.mul ((B.noise_base h.left).inv)
  rwa [show v * 1⁻¹ = v by standardize; simp] at k


end Assembly.Cab.Boiler

namespace Pas

abbrev Pallet (z : Archive) (p : HPrime) := z.k.fin p ⟶ᵢ HPerm z.Spect

variable {z : Archive} {p : HPrime}

@[internal] def Joint (a : Pallet z p) : Prop :=
  ★(∀ v w, SamePrime v w → a v = a w)

@[internal] def twist (a : Pallet z p) (u : Radio z p) : Radio z p :=
  ★(fun v σ i => u v σ (a (verticalAt v σ) i))

lemma Ringing.twist {u} (h : Ringing u) (a : Pallet z p) : Ringing (twist a u) := by
  standardize with h; exact fun _ _ _ _ => h ..


@[internal] def retied (a : Pallet z p) : z.main.localMat p :=
  ★ᵢ[z.Spect](fun v σ => strand _ (icast _
    (Matrix.of fun i j => if a (verticalAt v σ) i = j then 1 else 0)))


variable {a : Pallet z p}

lemma Joint.mantle (h : Joint a) : Mantle (retied a) := by
  standardize with h
  refine ⟨fun w => icast _ (Matrix.of fun i j => if a w i = j then 1 else 0),
    ?_,?_,fun _ _ => rfl⟩
  · intro w i j; simp only [icast_apply,Matrix.of_apply]; split <;> simp
  · intro v w e
    dsimp only
    rw [h v w e]

@[internal] def routing (a : Pallet z p) (v : z.k.fin p) (σ : z.k.Gal) : HPerm z.Spect :=
  ★(a (verticalAt v σ))

lemma retied_apply (v σ) :
    retied a v σ = z.k.hawser _ (zRot (routing a v σ)) := by standardize; rfl


private lemma apply_mul (A B : z.main.localMat p) (v σ) :
    (A*B) v σ = A v σ * B v σ := by standardize; rfl

lemma Joint.unit (h : Joint a) : z.main.UnitLocal (retied a) := by
  let b : Pallet z p := ★(fun w => (a w)⁻¹)
  have g : Joint b := by
    standardize with h; exact fun v w e => congrArg Inv.inv (h v w e)
  refine ⟨h.mantle.ok,_,g.mantle.ok,arr_ext fun v => arr_ext fun σ => ?_⟩
  rw [apply_mul,retied_apply,retied_apply,
    show routing b v σ = (routing a v σ)⁻¹ by standardize; rfl,
    ← NF.hawser_mul,zRot_mul_inv,NF.hawser_one]
  standardize; rfl


lemma tuner_twist (T : Torch z) (a : Pallet z p) (u) :
    retied a * tuner T u = tuner T (twist a u) * retied a := by
  refine arr_ext fun v => arr_ext fun σ => ?_
  have r (u : Radio z p) : tuner T u v σ = T.keys.cast (u v σ) := by standardize; rfl
  rw [apply_mul,apply_mul,retied_apply,r,r]
  apply T.keys.cast_hawser
  standardize; simp


end Pas

namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
local notation "T" => F.torch
local notation "δ" => z.main.G.res (Q 1600)

variable {B}

lemma Noise.twist {u v} (h : B.Noise u v) {a} (g : Joint a) :
    B.Noise (twist a u) (twist a v) := by
  let f := K.unit (retied a)
  have close : Mist δ (f • B.steam) B.steam :=
    (B.mantle_mist g.mantle g.unit).mono (by rtrop)
  have move {w} (k : Ringing w) : Mist δ (f • K.play T w • B.steam)
      (K.play T (Pas.twist a w) • B.steam) := by
    rw [← mul_smul]
    unfold f Deck.play
    rw [← K.unit_mul g.unit (k.unit T K.test),tuner_twist,
      K.unit_mul ((k.twist a).unit T K.test) g.unit,mul_smul]
    exact close.smul _
  exact ⟨h.left.twist a,h.right.twist a,
    (move h.left).symm.trans ((h.mist.smul f).trans (move h.right))⟩
