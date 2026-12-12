module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Rep
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateBasis
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso

/-!
# Residual representation and torsion

* Trace on prime power torsion.
* The residual matrices coming from bases of the Tate module are exactly
  the matrices of the action on prime torsion with respect to arbitrary bases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Module Function Matrix

namespace TateModule

variable {G : Type*} [AddCommGroup G]
variable {p : ℕ} [Fact p.Prime] (hp : Surjective (fun z : G => p • z))
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
include hp

lemma trace_red (b : Basis ι ℤ_[p] (TateModule G p)) (n : ℕ) (f : G →+ G) :
    LinearMap.trace (ZMod (p^n)) _ (torMap _ f) =
      PadicInt.toZModPow n (LinearMap.trace ℤ_[p] _ (induced p f)) := by
  rw [LinearMap.trace_eq_matrix_trace _ (redBasis b hp n),
    LinearMap.trace_eq_matrix_trace ℤ_[p] b, toMatrix_redBasis]
  simp [Matrix.trace]


omit [DecidableEq ι] in
lemma red_surj_basis : Surjective (fun b : Basis ι ℤ_[p] (TateModule G p) => redBasis b hp 1) := by
  intro c
  choose a ha using fun i => red_surjective hp 1 (c i)
  obtain ⟨b,hb⟩ := lift c a ha
  use b
  ext i : 1
  rw [redBasis_apply,hb,ha]

omit hp in
lemma unique_mod_p (φ : ℤ_[p] →+* ZMod p) : φ = PadicInt.toZMod := by
  ext x
  obtain ⟨n,hn⟩ : ∃ n : ℕ, PadicInt.toZMod x = n :=
    ⟨(PadicInt.toZMod x).val, (ZMod.natCast_zmod_val _).symm⟩
  have : x - n ∈ RingHom.ker PadicInt.toZMod := by simp [hn]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y,hy⟩ := this
  rw [hn, ← sub_eq_zero, ← map_natCast φ, ← map_sub, hy]
  simp


def BasisCorrespondence (m : ℕ) (φ : ℤ_[p] →+* ZMod m) (ι G : Type*)
    [Fintype ι] [DecidableEq ι] [AddCommGroup G] : Prop :=
  ∃ r : Basis ι ℤ_[p] (TateModule G p) → Basis ι (ZMod m) (torsion G m),
    Surjective r ∧ ∀ b (f : G →+ G),
      LinearMap.toMatrix (r b) (r b) (torMap _ f) =
        (LinearMap.toMatrix b b (induced p f)).map φ

lemma basis_corr : BasisCorrespondence p (p := p) PadicInt.toZMod ι G := by
  have : ∃ φ, BasisCorrespondence (p^1) (p := p) φ ι G :=
    ⟨PadicInt.toZModPow 1, _, red_surj_basis hp, fun b f => toMatrix_redBasis ..⟩
  rw [pow_one] at this
  obtain ⟨φ,hφ⟩ := this
  rwa [unique_mod_p φ] at hφ

end TateModule


namespace EC

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable (E : EC R)

/-- Action on torsion after base change. -/
def galTor (n : ℕ) (g : S ≃ₐ[R] S) :
    Module.End (ZMod n) ((E.map (algebraMap R S)).torsion n) :=
  TateModule.torMap n ((E.map _).mapToPt g.toRingHom (E.map_map_gal g))

lemma trTate_mod {p : Nat.Primes}
    (hp : Surjective (fun x : (E.map (algebraMap R S)).Pt => p.val • x))
    (b : Basis (Fin 2) ℤ_[p] ((E.map (algebraMap R S)).Tate p))
    (n : ℕ) (g : S ≃ₐ[R] S) :
    LinearMap.trace (ZMod (p.val^n)) _ (E.galTor _ g) = PadicInt.toZModPow n (E.trTate p g) :=
  TateModule.trace_red hp b n _

end

end EC

namespace Switch

open Arith
variable (E : EC ℚ) {p : Nat.Primes}

abbrev geometric := E.map (algebraMap ℚ qbar)

def Residual (ρ : Res p) : Prop :=
  ∃ b : Basis (Fin 2) (ZMod p) ((geometric E).torsion p),
    ∀ g : GQ, LinearMap.toMatrix b b (E.galTor p g) = (ρ g).val


lemma residual_iff (hp : Surjective (fun x : (geometric E).Pt => p.val • x)) (ρ : Res p) :
    Residual E ρ ↔ ∃ b : E.Frame p, (E.rho b).reduce = ρ := by
  obtain ⟨r,s,m⟩ := TateModule.basis_corr (ι := Fin 2) hp
  have eq (b : E.Frame p) (g : GQ) :
      LinearMap.toMatrix (r b) (r b) (E.galTor p g) = ((E.rho b).reduce g).val :=
    m b _
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨b,rfl⟩ := s c
    exact ⟨b, MonoidHom.ext fun g => Units.ext ((eq b g).symm.trans (hc g))⟩
  · rintro ⟨b,rfl⟩
    exact ⟨r b,eq b⟩

variable {E}

lemma Residual.mulVec {ρ : Res p} (h : Residual E ρ) :
    ∃ e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] ((geometric E).torsion p),
      ∀ (g : GQ) x, E.galTor p g (e x) = e ((ρ g).val *ᵥ x) := by
  obtain ⟨b,hb⟩ := h
  use b.equivFun.symm
  intro g x
  obtain ⟨y,rfl⟩ := b.equivFun.surjective x
  rw [← hb, LinearEquiv.symm_apply_apply]
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.toMatrix_mulVec_repr b b _ _).symm

lemma Residual.transfer {ρ : Res p} (h : Residual E ρ) {F : EC ℚ}
    (e : (geometric E).torsion p ≃ₗ[ZMod p] (geometric F).torsion p)
    (comm : ∀ (g : GQ) x, e (E.galTor p g x) = F.galTor p g (e x)) :
    Residual F ρ := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b.map e, fun g => ?_⟩
  rw [← hb]
  ext i j
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.map_apply,← comm]
  simp

end Switch


namespace EC

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {E F : EC R}
variable (p : Nat.Primes)


lemma Hom.galTate_tate_map (f : E.Hom F) (g : S ≃ₐ[R] S) (x) :
    F.galTate p g ((f.map (algebraMap R S)).tate p x) =
      (f.map (algebraMap R S)).tate p (E.galTate p g x) := by
  rw [← Hom.mapTo_refl, galTate_def, galTate_def,
    Hom.mapToTate_tate _ _ _ (E.map_map_gal g), Hom.mapTo_mapTo]
  have e : g.toRingHom.comp (algebraMap R S) = algebraMap R S := RingHom.ext g.commutes
  congr 3

def Iso.tateEquiv (σ : E.Iso F) : E.Tate p ≃ₗ[ℤ_[p]] F.Tate p :=
  LinearEquiv.ofLinearMap (σ.hom.tate p) (σ.symm.hom.tate p)
    (by rw [← Hom.tate_comp, σ.comp_symm,Hom.tate_one];rfl)
    (by rw [← Hom.tate_comp, σ.symm_comp,Hom.tate_one];rfl)

lemma trace_compatible {A M N : Type*} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {x : Module.End A M} {y : Module.End A N} (e : M ≃ₗ[A] N)
    (h : ∀ m, e (x m) = y (e m)) :
    LinearMap.trace A M x = LinearMap.trace A N y := by
  rw [← LinearMap.trace_conj' x e]
  congr 1
  ext m
  simp [h]

lemma Iso.trTate_eq (σ : E.Iso F) (g : S ≃ₐ[R] S) : E.trTate p g = F.trTate p g := by
  refine trace_compatible ((σ.map (algebraMap R S)).tateEquiv p) (fun x => ?_)
  change ((σ.map _).hom.tate p) _ = F.galTate p g (((σ.map _).hom.tate p) x)
  rw [Iso.map_hom, Hom.galTate_tate_map]

end EC
end OAI.NumberTheory.Transcendence.Modularity
