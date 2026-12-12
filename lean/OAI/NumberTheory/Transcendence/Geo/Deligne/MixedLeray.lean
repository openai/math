module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedCoeffs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.LerayTest
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Leray comparison for mixed complexes

L on the compactification with comparison to R on the open,
pure via the derived adjunction. R compared to B. Then the Hodge
filtration from L is compatible with the weights from B.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Coeffs.Log

open Deligne

universe u

variable {J : Type*} [Category* J] {S T : Sites.{u} J}
  {L : Coeffs.{u,u} T} {B R : Coeffs.{u,u} S}

structure PureOpen (W : L.WFil) (j : S.Map T) (a : L.Arrow R) (σ : R.Hom R)
    (b : B.Hom R) (c : B.Hom B) : Prop where
  nonneg i : (R.obj i).IsGE 0
  nonnegB i : (B.obj i).IsGE 0
  invol : σ.comp σ = Hom.id _
  base : a.base = j
  comm : σ.comp b = b.comp c
  qiso : b.Qiso
  opposed i : CxSh.Log.Opposed (W.obj i)
    ((j.app i).Radjoint (a.app i) (by rw [← Arrow.base_app, base])) ((σ.app i).Rpush (j.app i))

namespace PureOpen

variable {W : L.WFil} {j : S.Map T} {a : L.Arrow R} {σ : R.Hom R}
  {b : B.Hom R} {c : B.Hom B} (h : PureOpen W j a σ b c)

include h

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Hom.rg
  CxSh.Arrow.rg Geom.pushCx

lemma pure : Pure W (j.Radjoint a h.base) (σ.Rpush j) where
  nonneg i := (h.nonneg i).Rpush (j.app i)
  qiso i := by
    rw [Hom.Rpush_app]
    refine CxSh.Hom.Qiso.Rpush (fun x n => Involutive.bijective (fun y => ?_)) _
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.comp_app, ← Hom.comp_app,
      h.invol, Hom.id_app, CxSh.Hom.id_app, Cx.Hom.id_H]
    rfl
  opposed i := by
    rw [Sites.Map.Radjoint_app, Hom.Rpush_app]
    exact h.opposed i

lemma push_nonneg i : ((j.Rpush B).obj i).IsGE 0 :=
  (h.nonnegB i).Rpush (j.app i)

lemma push_qiso : (b.Rpush j).Qiso := by
  intro i
  rw [Hom.Rpush_app]
  exact (h.qiso i).Rpush _

variable (I : Integrator Jᵒᵖ)

lemma injective_cut (p n) :
    Injective (I.hmap (L.cut p).ι.rg n) :=
  h.pure.injective_cut I p n

lemma injective_weight (w n) :
    Injective (I.hmap ((j.weightTest B).inc w) n) :=
  h.pure.injective_dec I h.push_nonneg h.push_qiso w n

lemma leray_a (n z) :
    I.hmap (j.leray R) n (I.hmap a.rg n z) =
      I.hmap (j.Radjoint a h.base).rg n z := by
  have := j.leray_Radjoint_any (I.HF n)
    (fun _ hf => (ConcreteCategory.isIso_iff_bijective _).mpr (I.qiso hf n))
    (fun i => ⟨0,h.nonneg i⟩) a h.base
  rw [← AddMonoidHom.comp_apply, ← I.hmap_comp]
  exact ConcreteCategory.congr_hom this z

private lemma conjugate {n x y} (g : I.hmap σ.rg n y = I.hmap b.rg n x) :
    y = I.hmap b.rg n (I.hmap c.rg n x) := by
  rw [← I.hmap_square
    (show σ.rg.comp b.rg = b.rg.comp c.rg by rw [← Hom.rg_comp, h.comm, Hom.rg_comp]) n x,
    ← g, ← AddMonoidHom.comp_apply, ← I.hmap_comp, ← Hom.rg_comp, h.invol,
    Hom.rg_id, I.hmap_id]
  rfl

theorem identify {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B.Rsections) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap ((j.weightTest B).inc w) n y =
      I.hmap (j.weightTest B).via n (e x))
    (hp : ∀ p x z, I.hmap a.rg n z = I.hmap b.rg n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (L.cut p).ι.rg n y = z))
    (hk : ∀ x, I.hmap c.rg n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q := by
  have hl : Bijective (I.hmap (j.leray B) n) :=
    I.qiso (j.leray_qiso B fun i => ⟨0,h.nonnegB i⟩) n
  have hr : Injective (I.hmap (j.leray R) n) :=
    (I.qiso (j.leray_qiso R fun i => ⟨0,h.nonneg i⟩) n).1
  refine h.pure.identify I h.push_nonneg h.push_qiso
    (e.trans (AddEquiv.ofBijective _ hl)) hw ?_ ?_
  · intro p x z g
    refine hp p x z (hr ?_)
    rw [h.leray_a, ← I.hmap_square (b.leray j)]
    exact g
  · intro p x z g
    rw [hq]
    refine hp p (κ x) z ?_
    rw [← hk]
    refine h.conjugate I (hr ?_)
    rw [← I.hmap_square (σ.leray j), h.leray_a, ← I.hmap_square (b.leray j),
      ← AddMonoidHom.comp_apply, ← I.hmap_comp, ← Hom.rg_comp]
    exact g

end PureOpen
end OAI.NumberTheory.Transcendence.Coeffs.Log
