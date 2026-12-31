module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ConstituentAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Detect
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.LAG.SimpleEigenAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Eventide
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Bag
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Average
import OAI.NumberTheory.Langlands.URep.UnitBasis

/-!
# Recognize the measured coefficient

As a character directly on the motion group where it was measured.
Combine extremal spectrum, CH and L² rigidity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep _root_.Filter GlobalLanglandsGroup PNT
open scoped Topology InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ ℚ}
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

/-- A single weight sticks out even among tensor words. -/
private def Focus {k G : Type} [Field k] [Group G] (V : FRep k G) : Prop :=
  ∃ g, Flash (V.roots g) (3 * V.dim)

private lemma thin {G H k : Type} [Group G] [Group H] [Field k]
    (X : FRep k G) (f : H →* G)
    (h : ∀ S : FRep k H, S.Simple → S.homDim (X.comp f) ≤ 1)
    (S : FRep k G) (hs : S.Simple) : S.homDim X ≤ 1 := by
  let R := S.comp f
  obtain ⟨V, hv⟩ := R.exists_simple_sub hs.dim_pos
  let L : S.Hom X →ₗ[k] (R.sub V).Hom (X.comp f) :=
    { toFun := fun p => (S.compHom X f p).comp (R.subtype V)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine le_trans (LinearMap.finrank_le_finrank_of_injective (f := L) ?_) (h _ hv)
  apply (injective_iff_map_eq_zero L).mpr
  intro p hp
  by_contra ne
  have := hv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : R.sub V)
  apply hx
  apply R.subtype_injective V
  apply hs.injective ne
  change L p x = L p 0
  rw [hp]
  rfl

private theorem focused [LAG.SimpleEigenAPI]
    (solo : Solo X) (c : X.IsContinuous) : Focus X := by
  classical
  obtain ⟨sx, N, hn, solo⟩ := solo
  have hi (H : Subgroup (AbsGal ℚ)) (ho : IsOpen (H : Set (AbsGal ℚ))) (hf : H.FiniteIndex) :
      LAG.Solitary (X.comp H.subtype) := by
    let O : OpenSubgroup (AbsGal ℚ) := ⟨N ⊓ H, hn.inter ho⟩
    have : O.toSubgroup.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff_finite_quotient]
      generalize O = O'
      infer_instance
    let M := O.toSubgroup.normalCore
    have op : IsOpen (M : Set (AbsGal ℚ)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ O.isClosed)
    have le : M ≤ N ⊓ H := O.toSubgroup.normalCore_le
    exact ⟨sx.dim_pos, sx.semisimple.res H,
      thin _ (Subgroup.inclusion (le.trans inf_le_right))
        (solo M (le.trans inf_le_left) op inferInstance)⟩
  simpa [Focus, flash_iff, roots_power] using
    LAG.SimpleEigenAPI.exists_solo X c hi (3 * X.dim)

private lemma flash_open [LAG.SimpleEigenAPI] (c : X.IsContinuous) (d : ℕ) :
    IsOpen {g | Flash (X.roots g) d} := by
  classical
  have h := LAG.SimpleEigenAPI.isOpen_simple X c d
  simpa [flash_iff, roots_power] using h

private lemma freq [LAG.SimpleEigenAPI] [FrobeniusDensity] (c : X.IsContinuous) (h : Focus X) :
    ∃ᶠ v in cofinite, Flash (tones ι a X v) (3 * X.dim) := by
  have hit := FrobeniusDensity.frequently (flash_open c (3 * X.dim)) h
  refine Frequently.filter_mono ?_ degreeOne_le_cofinite
  refine hit.mono ?_
  rintro v ⟨g, p⟩
  have z := p (AbsGal.aFrob _) (by simp)
  rw [tones, show (fun z ↦ pitchWeight a v * ι z) = (pitchWeight a v * ·) ∘ ι from rfl, ← Multiset.map_map]
  refine Flash.scale ?_ (pitchWeight_ne a v)
  apply Flash.map
  simpa only [Set.mem_ofPred, roots_conj, aFrobRoots, FinPlace.aFrob] using z

private theorem characterization [PeriodRings] [GeoAPI] [IdealTheorem] [FrobeniusDensity] [ClearPNT]
    [LAG.SimpleEigenAPI] [LocSM1 K] [LocSmoothSM1 K]
    (h : Focus X) (c : Clear ι a X) (sx : X.Simple) {f : Formal (ZF K e)}
    (pos : ∀ d, 0 ≤ f d) (p : Fits ι a X (value f)) :
    ∃ d : UDual (ZF K e), value f = d.char := by
  have one : ∃ d, f d = 1 := by
    refine hit (n := X.dim) pos (fun v ↦ tones ι a X v) ?_ ?_
    · filter_upwards [p] with v hv
      refine ⟨by simp [tones, aFrobRoots], fun n => ?_⟩
      rw [hv, note_tones]
      simp
    · exact (freq (ι := ι) (a := a) c.geo.isContinuous h).mono
        fun _ fl ↦ fl.band (mul_pos (by decide) sx.dim_pos)
  obtain ⟨d, eq⟩ := one
  exact ⟨d, p.single c sx eq⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (γ : ZF K e →* (V ≃ₗᵢ[ℂ] V))
  (hc : ∀ x, Continuous (fun g => γ g x)) (o : V)

include hc

omit [HasLoc K] in
private lemma tendsto_action {z} {l} (h : Listens l z) (x : V) :
    Tendsto (fun g => γ g x) l (𝓝 (γ z x)) := by
  let r : ZF K e →* Module.End ℂ V :=
    { toFun := fun g => (γ g).toLinearEquiv.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro _ _; rw [map_mul]; rfl }
  obtain ⟨R, u, p⟩ := URep.exists_isometry r hc (fun g => (γ g).norm_map)

  let lin := (Matrix.toLpLinAlgEquiv 2).toLinearMap.flip (u x)
  have q (g) : γ g x = u.symm (lin (R.ρ g)) := u.eq_symm_apply.mpr (p g x)
  simp only [q]
  exact ((u.symm.continuous.comp lin.continuous_of_finiteDimensional).tendsto _).comp (h R)

variable [LocSM1 K]

private lemma central
    (h : ∀ᶠ v in cofinite, ∃ c, ∀ g, ⟪o, γ (g * aFrob K e v * g⁻¹) o⟫_ℂ = c)
    (g z) :
    ⟪o, γ (g * z * g⁻¹) o⟫_ℂ = ⟪o, γ z o⟫_ℂ := by
  let P (y) := ⟪o, γ (g * y * g⁻¹) o⟫_ℂ = ⟪o, γ y o⟫_ℂ
  have hv : ∀ᶠ v in cofinite, ∀ b, P (b * aFrob K e v * b⁻¹) := by
    filter_upwards [h]
    rintro v ⟨c, hc⟩ b
    unfold P
    rw [hc b, ← hc (g * b), mul_inv_rev]
    simp only [mul_assoc]
  obtain ⟨l, _, u, p⟩ := listen_frob hv z
  have t : Tendsto (fun y ↦ γ (g * y * g⁻¹) o) l (𝓝 (γ (g * z * g⁻¹) o)) := by
    simp only [map_mul]
    exact ((γ g).continuous.tendsto _).comp (tendsto_action γ hc u (γ g⁻¹ o))
  exact tendsto_nhds_unique (tendsto_const_nhds.inner t)
    ((tendsto_const_nhds.inner (tendsto_action γ hc u o)).congr' (p.mono fun _ hy => hy.symm))

public theorem recognize [LocSmoothSM1 K]
    [PeriodRings] [GeoAPI] [IdealTheorem] [FrobeniusDensity] [ClearPNT] [LAG.SimpleEigenAPI]
    (solo : Solo X) (c : Clear ι a X)
    (h : ∀ᶠ v in cofinite, ∃ z, ∀ g, ⟪o, γ (g * aFrob K e v * g⁻¹) o⟫_ℂ = z)
    (fit : Fits ι a X (fun z => X.dim * ⟪o, γ z o⟫_ℂ)) :
    ∃ d : UDual (ZF K e), ∀ z, X.dim * ⟪o, γ z o⟫_ℂ = d.char z := by
  obtain ⟨f, pos, av⟩ := Average.coefficient γ hc o
  have e : value ((X.dim : ℝ) • f) = fun z => X.dim * ⟪o, γ z o⟫_ℂ := by
    funext z
    rw [value_smul, av z _ (fun g => central γ hc o h g z), Complex.ofReal_natCast]
  rw [← e] at fit
  obtain ⟨d, hd⟩ := characterization (focused solo c.geo.isContinuous) c solo.1
    (fun i => mul_nonneg (Nat.cast_nonneg _) (pos i)) fit
  rw [e] at hd
  exact ⟨d, congrFun hd⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
