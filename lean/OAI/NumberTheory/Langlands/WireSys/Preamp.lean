module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-! # Restricting an amplifier along a wire embedding -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {N : Ac} [Tensor N] {E : N}

/-- Spectate on both sides of an embedding. -/
def Emb.underSpectator {P Q : WireSys N} (e : P.Emb Q) (h : P.mass E = 1) :
    (P.spectate E h).Emb (Q.spectate E ((e.mass_eq E).symm.trans h)) where
  toHom := e.toHom.pull _
  app_cyl Y X u := by
    change e (P.ten.cyl12 _ _) = Q.ten.cyl12 _ (e _)
    rw [TensorPP.cyl12, e.app_map, e.app_cyl]
    rfl
  rk_app := e.rk_app

namespace Amplifier

variable {S T : Store} {B : ChartBook S} {K : PackOn B N} {P Q R : WireSys N}
  (A : Q.Amplifier K R) (f : P.Emb Q)

/-- Precompose an amplifier. -/
def pre : P.Amplifier K R where
  small i := (f.mass_eq _).trans (A.small i)
  base := A.base.comp f
  hide i := (A.hide i).comp (f.underSpectator _)
  hide_install {i j k} h X p := by
    change A.close k (f (K.install P h p)) = A.close j (f p)
    rw [PackOn.install, f.app_map, f.app_lcyl]
    exact A.close_install h _
  hide_lcyl i X p := by
    change A.close i (f (P.ten.lcyl _ p)) = A.base (f p)
    rw [f.app_lcyl, A.close_lcyl]

theorem pre_close (i) {X} (p : P.pred (K.bat i ⊗ₒ X)) :
    (A.pre f).close i p = A.close i (f p) := rfl

theorem pre_base {X} (p : P.pred X) :
    (A.pre f).base p = A.base (f p) := rfl

variable {A f}

theorem Full.pre (h : A.Full) (s : ∀ {X}, Function.Surjective (f.app (X := X))) :
    (A.pre f).Full := by
  intro X p
  obtain ⟨i, q, rfl⟩ := h p
  obtain ⟨u, rfl⟩ := s q
  exact ⟨i, u, rfl⟩

theorem Dances.pre {ρ : S.Hom T} {V} (h : A.Dances ρ V) (f : P.Emb Q) :
    (A.pre f).Dances ρ V where
  support i p := h.support i (f p)
  equiv e X p := by
    rw [pre_close, pre_close, h.equiv e, PackOn.relocate, PackOn.relocate, f.app_map]

end Amplifier
end OAI.NumberTheory.Langlands.WireSys
