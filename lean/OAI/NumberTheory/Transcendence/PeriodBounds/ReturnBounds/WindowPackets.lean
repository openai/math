module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketCount
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic

/-!
# Window yields packets

Shrink the affine base to arrange finite étale, as seen both
over E and over the rationals; shrink further for the avoidance.
Use this localized algebra to test the window. Its specialization
at the witness must be a domain, which first guarantees we are in
the prescribed open, and then guarantees the whole specialization
of our affine algebra is a field. Geometric fibers over each fixed
embedding of E have size the degree. Thus we can apply PacketCount.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MvPolynomial Module
open scoped TensorProduct

variable {σ E T F : Type} [Field E] [CommRing T] [Field F]

section

variable [Algebra E T]

lemma fiber_mem (b : σ → T) (i : E →+* F) (z : σ → F) (t : T →+* F) :
    t ∈ fiber i b z ↔ t.comp (aeval b).toRingHom = eval₂Hom i z := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact RingHom.ext fun P => eval₂_comp_left ..
  · intro h
    constructor
    · ext a
      simpa using RingHom.congr_fun h (C a)
    · funext j
      simpa using RingHom.congr_fun h (X j)

lemma fiber_card [IsAlgClosed F] (b : σ → T) (i : E →+* F) (z : σ → F) (d : MvPolynomial σ E)
    (hc : letI := (aeval (R := E) b).toAlgebra; Clean d T)
    (hz : eval₂ i z d ≠ 0) :
    (fiber i b z).ncard = sheetDegree E b := by
  let := (aeval (R := E) b).toAlgebra
  let := (eval₂Hom i z).toAlgebra
  let e : fiber i b z ≃ (T →ₐ[MvPolynomial σ E] F) :=
    { toFun := fun t =>
        { t.1 with commutes' := RingHom.congr_fun ((fiber_mem ..).mp t.2) }
      invFun := fun f => ⟨f.toRingHom, (fiber_mem ..).mpr f.comp_algebraMap⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  exact hc.card (isUnit_iff_ne_zero.mpr hz)

variable {b : σ → T}

lemma sheet_clean [IsDomain T] [Algebra.FiniteType E T] [CharZero E] [Finite σ] [GenericEtale]
    (h : 0 < sheetDegree E b) :
    letI := (aeval (R := E) b).toAlgebra
    ∃ d : MvPolynomial σ E, d ≠ 0 ∧ Clean d T := by
  let := (aeval (R := E) b).toAlgebra
  have : IsScalarTower E (MvPolynomial σ E) T :=
    .of_algebraMap_eq fun _ => ((aeval b).commutes _).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType E (MvPolynomial σ E) T
  exact exists_clean h

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma common_open [IsDomain T] [Algebra.FiniteType E T] [NumberField E]
    [Algebra ℚ T] [Finite σ] [GenericEtale] (h : 0 < sheetDegree E b)
    {a : T} (ha : a ≠ 0) :
    letI := (aeval (R := ℚ) b).toAlgebra
    letI := (aeval (R := E) b).toAlgebra
    ∃ d : MvPolynomial σ ℚ, aeval b d ≠ 0 ∧ a ∣ aeval b d ∧
      Clean d T ∧ Clean (d.map (algebraMap ℚ E)) T := by
  let := (aeval (R := ℚ) b).toAlgebra
  let := (aeval (R := E) b).toAlgebra
  let A := MvPolynomial σ ℚ
  let R := MvPolynomial σ E
  have hr : Algebra.IsAlgebraic R T := algebraic_finrank_pos h
  have : IsScalarTower A R T :=
    .of_algebraMap_eq fun P => (aeval_map_algebraMap E _ P).symm
  have halg := Algebra.IsAlgebraic.trans A R T
  have hinj : Function.Injective (algebraMap A T) := by
    rw [IsScalarTower.algebraMap_eq A R T]
    exact (injective_finrank_pos h).comp (map_injective _ (algebraMap ℚ E).injective)
  have := (faithfulSMul_iff_algebraMap_injective A T).mpr hinj
  have : Algebra.FiniteType ℚ T := .trans (S := E) inferInstance inferInstance
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ A T
  obtain ⟨d₀, hd₀, c₀⟩ := GenericEtale.exists_finite_etale A T
  obtain ⟨e, he, ce⟩ := sheet_clean h
  obtain ⟨d₁, hd₁, h₁⟩ := exists_dvd_map_of_isAlgebraic (R := ℚ) he
  obtain ⟨d₂, hd₂, h₂⟩ :=
    (halg.1 a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  exact ⟨d₀ * d₁ * d₂, (map_ne_zero_iff _ hinj).mpr (mul_ne_zero (mul_ne_zero hd₀ hd₁) hd₂),
    h₂.trans (map_dvd _ (dvd_mul_left ..)),
    Clean.mono c₀ (dvd_mul_of_dvd_left (dvd_mul_right ..) _),
    ce.mono (h₁.trans (map_dvd _ (dvd_mul_of_dvd_left (dvd_mul_left ..) _)))⟩

end

variable {disk : Set (σ → F)} {H r : ℝ}

private lemma witness (win : Window disk H r) [Algebra (MvPolynomial σ ℚ) T] [IsDomain T]
    {d : MvPolynomial σ ℚ} (hd : algebraMap (MvPolynomial σ ℚ) T d ≠ 0) (c : Clean d T) :
    let A := MvPolynomial σ ℚ
    ∃ (Q : Type) (_ : Field Q) (_ : NumberField Q) (z : σ → Q),
      letI := (aeval (R := ℚ) z).toAlgebra
      aeval z d ≠ 0 ∧ 1 + Arith.affineHeight z ≤ H ∧
      r * finrank ℚ Q ≤ ({τ : Q →+* F | τ ∘ z ∈ disk}).ncard ∧
      ∃ (L : Type) (_ : Field L) (_ : NumberField L)
        (_ : Algebra A L) (_ : Algebra Q L) (_ : Algebra T L)
        (_ : IsScalarTower A Q L) (_ : IsScalarTower A T L), Algebra.IsPushout A Q T L := by
  intro A
  have := c.etale
  have := domain_away hd
  obtain ⟨Q, _, _, z, dom, ht, mass⟩ := win (Localization.Away d ⊗[A] T)
  let := (aeval (R := ℚ) z).toAlgebra
  obtain ⟨unit, hdom⟩ := domain_base dom
  have fin := (c.baseChange unit).1
  let L := Q ⊗[A] T
  let : Field L := (IsField.of_isDomain_of_finite Q L).toField
  let : Algebra T L := Algebra.TensorProduct.rightAlgebra
  have : NumberField L := NumberField.of_module_finite Q L
  exact ⟨Q, _, inferInstance, z, unit.ne_zero, ht, mass,
    L, _, this, _, _, _, _, _, inferInstance⟩

theorem PacketBridge.of_prerequisites : GenericEtale → PacketBridge := by
  intro ge σ _ F _ _ _ disk H r w E _ _ T _ _ _ _ b h a ha
  let := Algebra.compHom T (algebraMap ℚ E)
  let A := MvPolynomial σ ℚ
  let := (aeval (R := ℚ) b).toAlgebra
  let := (aeval (R := E) b).toAlgebra
  obtain ⟨d, hd, dv, c, c'⟩ := common_open h ha
  obtain ⟨Q, _, _, z, nz, ht, mass, L, _, _, _, _, _, _, _, po⟩ := witness w hd c
  let := (aeval (R := ℚ) z).toAlgebra
  let := Algebra.compHom L (algebraMap E T)
  have : IsScalarTower E T L := .of_algebraMap_eq' rfl
  let p := IsScalarTower.toAlgHom E T L
  let j := algebraMap Q L
  have eq (P : A) : p (aeval b P) = j (aeval z P) :=
    (IsScalarTower.algebraMap_apply A T L P).symm.trans (IsScalarTower.algebraMap_apply A Q L P)
  have avoid : p a ≠ 0 :=
    ne_zero_of_dvd_ne_zero ((eq d).trans_ne ((map_ne_zero j).mpr nz)) (map_dvd p dv)
  suffices Full F b z j p from this.sample ht mass avoid
  refine ⟨?_, ?_, ?_, h⟩
  · funext i
    simpa using eq (X i)
  · intro τ t hb
    have hsq : τ.comp (algebraMap A Q) = t.comp (algebraMap A T) := by
      apply RingHom.ext
      intro P
      change τ (aeval z P) = t (aeval b P)
      rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left, hb]
      exact congrArg (fun f => eval₂ f (τ ∘ z) P) (Subsingleton.elim ..)
    obtain ⟨φ, hφ, hφ'⟩ := po.exists_ringHom hsq
    exact ⟨φ, ⟨hφ,hφ'⟩, fun ψ hψ => po.ringHom_ext (hψ.1.trans hφ.symm) (hψ.2.trans hφ'.symm)⟩
  · intro i τ
    apply fiber_card _ _ _ _ c'
    rw [eval₂_map]
    have hn := (map_ne_zero τ).mpr nz
    rw [aeval_def, eval₂_comp_left] at hn
    rwa [Subsingleton.elim (i.comp (algebraMap ℚ E)) (τ.comp (algebraMap ℚ Q))]

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
