module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget

/-!
# Differential of an algebraic group morphism
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S} {R : Type} [CommRing R]

lemma alg_zero (f : G ⟶ H) (s : S.pt R) :
    f.alg.hom.pt (0 : G.pt s).val = (0 : H.pt s).val := by simp

section Differential

variable [IsLocalRing R] {s : S.pt R}

/-- Differential at zero. -/
def Hom.d (f : G ⟶ H) (s : S.pt R) : G.Lie s →ₗ[R] H.Lie s :=
  (Lie.tanEquiv H s).symm.toLinearMap.comp <|
    (f.alg.hom.dPt (𝟙 S) (by simp) (alg_zero f s)).comp (Lie.tanEquiv G s).toLinearMap

lemma tan_d (f : G ⟶ H) (v : G.Lie s) :
    (f.d s v).tan = f.alg.hom.dPt (𝟙 S) (by simp) (alg_zero f s) v.tan := rfl

lemma d_raw (f : G ⟶ H) (v : G.Lie s) (a : H.alg.X.Raw) :
    (f.d s v).tan.raw a = v.tan.raw (f.alg.hom.rawMap a) := by
  rw [tan_d, Scheme.Hom.dPt_raw]

@[simp] lemma d_id : (𝟙 G : G ⟶ G).d s = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Lie.ext_regAt
  intros; simp [d_raw]

@[simp] lemma d_comp (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).d s = (g.d s).comp (f.d s) := by
  apply LinearMap.ext
  intro v
  apply Lie.ext_regAt
  intros; simp [d_raw]

lemma congr_d {f g : G ⟶ H} (w : f = g) (v : G.Lie s) :
    f.d s v = g.d s v := by rw [w]

@[simp] lemma hom_inv_d (e : G ≅ H) (v : G.Lie s) : e.inv.d s (e.hom.d s v) = v := by
  simpa only [d_comp, d_id, LinearMap.comp_apply, LinearMap.id_apply]
    using congr_d e.hom_inv_id v

@[simp] lemma inv_hom_d (e : G ≅ H) (v : H.Lie s) : e.hom.d s (e.inv.d s v) = v :=
  hom_inv_d e.symm v

def dEquiv (e : G ≅ H) (s : S.pt R) : G.Lie s ≃ₗ[R] H.Lie s where
  __ := e.hom.d s
  invFun := e.inv.d s
  left_inv := hom_inv_d e
  right_inv := inv_hom_d e

@[simp] lemma dEquiv_apply (e : G ≅ H) (v : G.Lie s) :
    dEquiv e s v = e.hom.d s v := rfl

@[simp] lemma dEquiv_symm (e : G ≅ H) :
    (dEquiv e s).symm = dEquiv e.symm s := rfl

@[simp] lemma d_one : (1 : G.End).d s = LinearMap.id := d_id

@[simp] lemma d_mul (f g : G.End) :
    (f * g).d s = (f.d s).comp (g.d s) := d_comp g f

end Differential

section Complex

variable {s : S.pt ℂ}

lemma Hom.continuous_pt (f : G ⟶ H) (s : S.pt ℂ) : Continuous (f.pt s) := by
  rw [isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, ← alg_val]
  exact f.alg.hom.continuous_pt.comp continuous_val

lemma IsLine.comp (f : G ⟶ H) {v : G.Lie s} {p : ℂ →+ G.pt s} (hp : IsLine p v) :
    IsLine ((f.pt s).comp p) (f.d s v) where
  cont := (f.continuous_pt s).continuousAt.comp hp.cont
  deriv a ha := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, ← alg_val,
      Scheme.pt.eval_pt, d_raw]
    apply hp.deriv
    apply Scheme.RegAt.map
    rw [← Scheme.pt.support_pt, alg_zero]; exact ha

end Complex

end OAI.NumberTheory.Transcendence.AGp
