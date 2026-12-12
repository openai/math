module

public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkTie

/-!
# Katz connection on relative de Rham cohomology

Repackage from coefficients to `LogFam.hcell`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace LogFam

attribute [local irreducible] DMap.hcell

variable {S T : LogSch}
variable {J : Type*} [Category* J]

def katz (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm) (W : Cell J) (i : ℤ) :
    AddMonoid.End (hcell F W i) :=
  conn F p w W i

variable {F : J ⥤ LogFam S} {p : S ⟶ T} {w : p.OneForm}
variable {W : Cell J} {i : ℤ}
variable {R : Type} [CommRing R] {α : R →+* S.X.𝒪.Sections}

lemma hcoeff_katz (α : R →+* S.X.𝒪.Sections) (x : hcell F W i) :
    hcoeff F α W i (katz F p w W i x) =
      conn F p w W i (hcoeff F α W i x) := rfl

attribute [local irreducible] DR hcoeff katz

theorem Transverse.katz_smul (h : Transverse F p w)
    {r r' : R} (hr : HasDeriv p w (α r) (α r')) (x : hcell F W i) :
    letI := drScalar F α
    katz F p w W i (r • x) = r • katz F p w W i x + r' • x := by
  let := drScalar F α
  let := (constMap F α).scalar
  apply (hcoeff F α W i).injective
  simp only [map_add, hcoeff_katz, map_smul (hcoeff F α W i)]
  exact h.conn_smul hr _

theorem DMap.katz_hcell {S' T' : LogSch} {F' : J ⥤ LogFam S'}
    {p' : S' ⟶ T'} {w' : p'.OneForm} {u : S' ⟶ S} {v : T' ⟶ T}
    (f : DMap F' F u) (e : u ≫ p = p' ≫ v)
    (hew : (allows_square e).omegaMap.sections w = w')
    (h : Transverse F p w) (h' : Transverse F' p' w')
    (x : LogFam.hcell F W i) :
    katz F' p' w' W i (f.hcell W i x) = f.hcell W i (katz F p w W i x) := by
  let := drScalar F' (RingHom.id _)
  let := (constMap F' (RingHom.id _)).scalar
  apply (hcoeff F' (RingHom.id _) W i).injective
  rw [hcoeff_katz, hcoeff_hcell (.id _), hcoeff_hcell (.id _), hcoeff_katz]
  exact f.conn_hcell e hew h h' _

end LogFam

namespace Katz

open Polynomial

lemma LogConnection.transport {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ[X] M] [Module ℂ[X] N] {d : ℂ[X]} {D : M →+ M} {D' : N →+ N}
    (h : LogConnection d D') (e : M ≃ₗ[ℂ[X]] N) (he : ∀ x, e (D x) = D' (e x)) :
    LogConnection d D where
  leibniz r x := e.injective <| by
    simp only [map_add, map_smul e, he]
    exact h.leibniz _ _
  reduced := h.reduced
  lift_root z p hp s hs y t hy := by
    have hy' := congrArg e hy
    simp only [map_sub, map_smul e, he] at hy'
    obtain ⟨x,a,b⟩ := h.lift_root z p hp s hs _ _ hy'
    exact ⟨e.symm x, e.injective (by rw [map_smul, e.apply_symm_apply, a]),
      e.injective (by rw [map_sub, map_smul, he, e.apply_symm_apply, b])⟩

end Katz

namespace LogFam

attribute [local irreducible] DR hcoeff katz DMap.hcell

open Polynomial

variable {S T : LogSch} {J : Type*} [Category* J]
variable {F : J ⥤ LogFam S} {p : S ⟶ T} {w : p.OneForm}

theorem Transverse.logConnection_katz (h : Transverse F p w)
    (β : ℂ[X] →+* S.X.𝒪.Sections) (d : ℂ[X])
    (hc : ∀ a, HasDeriv p w (β (C a)) 0)
    (hx : HasDeriv p w (β Polynomial.X) (β d))
    (hd : ∀ z, d.eval z = 0 → (derivative d).eval z ≠ 0)
    (ht : ∀ z, d.eval z = 0 → ∀ s, (s / (derivative d).eval z).re ∉ Set.Ico 0 1 →
      ∀ j, (F.obj j).TwistExact p w (β (Polynomial.X - C z)) (β (C s)))
    (W : Cell J) (i : ℤ) :
    letI := drScalar F β
    Katz.LogConnection d (katz F p w W i) :=
  letI := drScalar F β
  letI := (constMap F β).scalar
  (h.logConnection β d hc hx hd ht W i).transport (hcoeff F β W i) (hcoeff_katz β)

end LogFam
end OAI.NumberTheory.Transcendence
