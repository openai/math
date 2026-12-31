module

public import OAI.NumberTheory.Langlands.AutoFamily.AutoModel
public import OAI.NumberTheory.Langlands.SmRep.HasSatake.Smooth
public import OAI.NumberTheory.Langlands.RS.Coupling
public import OAI.NumberTheory.Langlands.RS.PacketRoots
public import OAI.NumberTheory.Langlands.Satake.Unramified
import OAI.NumberTheory.Langlands.Satake.Dual
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.Tilde
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.EpsilonFactors

/-! Matching the pair integrals on vacuum vectors almost everywhere. -/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open Extensions

open MGL Satake

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Has Satake eigenvalues on the spherical part. -/
def Fiber.HasEigen (A : Fiber (MGL n K)) (R : Multiset ℂ) : Prop :=
  ∀ (L : A.V →L[ℂ] ℂ) x, (∀ g ∈ maxK n K, A.act g x = x) →
    Satake.HasEigen R (A.coeff L x)

variable {R : Multiset ℂ} {ψ : AddCharacter K} {W : MGL n K → ℂ}

structure Normalized (ψ : AddCharacter K) (R : Multiset ℂ)
    (W : MGL n K → ℂ) : Prop where
  wh : ψ.IsWhittaker W
  eigen : HasEigen R W
  one : W 1 = 1

private lemma Normalized.tilde (h : Normalized ψ R W) :
    Normalized ψ⁻¹ (R.map (·⁻¹)) (tilde W) where
  wh := h.wh.tilde
  eigen := h.eigen.dual _
  one := by
    simpa [RS.tilde] using (h.eigen.right 1 long_mem_maxK).trans h.one

private lemma Normalized.conjugate (h : Normalized ψ R W) :
    Normalized ψ⁻¹ (R.map conj) (fun g => conj (W g)) where
  wh := h.wh.conj
  eigen := {
    card := by rw [Multiset.card_map]; exact h.eigen.card
    right := by intros g _ hk; rw [h.eigen.right g hk]
    hecke := by
      intro r hr g
      rw [← map_sum, h.eigen.hecke r hr]
      simp [Satake.eigen, Multiset.esymm_map]
  }
  one := by rw [h.one, map_one]

end

def Family.HasEigen (A : Family n F) (R : RootSeq F) : Prop :=
  ∀ᶠ v in cofinite, (A (.finite v)).HasEigen (R v)

structure WhSphericalAE (ψ : ∀ v : Place F, AddCharacter v.Comp) (R : RootSeq F)
    (w : ∀ v : Place F, MGL n v.Comp → ℂ) : Prop where
  normalized : ∀ᶠ v in cofinite, Normalized (ψ (.finite v)) (R v) (w (.finite v))

variable {ψ : ∀ v : Place F, AddCharacter v.Comp}
  {R : RootSeq F} {w : ∀ v : Place F, MGL n v.Comp → ℂ}

lemma WhSphericalAE.tilde (h : WhSphericalAE ψ R w) :
    WhSphericalAE ψ⁻¹ (fun v => (R v).map (·⁻¹)) (fun v => tilde (w v)) :=
  ⟨h.normalized.mono fun _ hv => hv.tilde⟩

lemma WhSphericalAE.conjugate (h : WhSphericalAE ψ R w) :
    WhSphericalAE ψ⁻¹ (fun v => (R v).map conj) (fun v g => conj (w v g)) :=
  ⟨h.normalized.mono fun _ hv => hv.conjugate⟩

private lemma tendsto_finite :
    Tendsto (Place.finite (K := F)) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (fun _ _ => Place.finite.inj)

lemma Realization.WhFactors.sphericalAE {A : Family n F} {vac : A.Vec}
    {W : Realization A} (l : W.WhFactors ψ vac) (hv : A.IsVacuum vac)
    (h : A.HasEigen R) {x} (hx : ∀ᶠ v in cofinite, x v = vac v) :
    WhSphericalAE ψ R (l.coeff x) where
  normalized := by
    filter_upwards [h, tendsto_finite.eventually ((hv.and hx).and l.normalized)] with v h h'
    obtain ⟨⟨hf, hx⟩, hn⟩ := h'
    refine ⟨l.wh_coeff _ _, h _ _ (hx.symm ▸ hf), ?_⟩
    simpa [coeff, Fiber.coeff, hx] using hn

def SphericalChars (ψ : ∀ v : Place F, AddCharacter v.Comp) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite,
    ψ (.finite v) ≠ 1 ∧ (ψ (.finite v)).conductor = 0 ∧
    (ψ (.finite v))⁻¹.conductor = 0 ∧
    (stdCharacter (Place.finite v).Comp).haar (integers (Place.finite v).Comp) = 1

lemma SphericalChars.inv (h : SphericalChars ψ) : SphericalChars ψ⁻¹ := by
  filter_upwards [h]
  rintro v ⟨h,h1,h2,h3⟩
  exact ⟨inv_ne_one.mpr h,h2,by simpa using h1,h3⟩

variable {m : ℕ} {b : Balanced} {R' : RootSeq F}

theorem matchesAlmost [Unramified] (hm : 0 < m)
    {w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ} {w' : ∀ v : Place F, MGL m v.Comp → ℂ}
    (hw : WhSphericalAE ψ R w) (hw' : WhSphericalAE ψ⁻¹ R' w') (hψ : SphericalChars ψ)
    {Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ)
    {D : EulerData F} (hg : ∀ᶠ S in atTop, ∃ a, (D.omit S).HasGrowth a)
    (hr : ∀ᶠ v in cofinite, D.roots v = (R v).tensor (R' v)) :
    MatchesAlmost b w w' Φ D := by
  filter_upwards [hg, eventually_off_finset hw.normalized,
      eventually_off_finset hw'.normalized, eventually_off_finset hψ,
      eventually_off_finset hr, eventually_off_finset (tendsto_finite.eventually hΦ.standard)]
    with S hg hw hw' hψ hr hΦ
  refine ⟨hg, fun v hv => D.roots_omit_of_mem _ hv, ?_⟩
  obtain ⟨a,ha⟩ := hg
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop a)] with s hs v hv
  have he := (D.roots_omit_of_notMem S hv).trans (hr v hv)
  have hp := hψ v hv
  have h := hw v hv
  have h' := hw' v hv
  have hw : SphWh _ _ _ := ⟨hp.1, hp.2.1, h.wh, h.eigen⟩
  have hw' : SphWh (ψ (.finite v))⁻¹ _ _ := ⟨inv_ne_one.mpr hp.1, hp.2.2.1, h'.wh, h'.eigen⟩
  have hq : resCard (Place.finite v).Comp = v.q := v.resCard_comp
  rw [(Unramified.integral hm b hw hw' hp.2.2.2 (fun _ => hΦ v hv) ?_).2, h.one, h'.one,
    one_mul, one_mul, ← he, hq]
  · rfl
  · rw [← he, hq]
    exact ha.norm_lt hs v

theorem Datum.WithRoots.matchesAlmost [Unramified]
    {w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ} {w' : ∀ v : Place F, MGL m v.Comp → ℂ}
    {D : Datum F} (h : D.WithRoots R R') (hm : 0 < m)
    (hw : WhSphericalAE ψ R w) (hw' : WhSphericalAE ψ⁻¹ R' w') (hψ : SphericalChars ψ)
    {Φ Φ' : ∀ v : Place F, (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ) (hΦ' : IsPureSB Φ') :
    MatchesAlmost b w w' Φ D.fwd ∧
    MatchesAlmost b (fun v => tilde (w v)) (fun v => tilde (w' v)) Φ' D.bwd :=
  ⟨RS.matchesAlmost hm hw hw' hψ hΦ
     (h.growth.mono fun _ => And.left) (h.tensor.mono fun _ => And.left),
   RS.matchesAlmost hm hw.tilde hw'.tilde hψ.inv hΦ'
     (h.growth.mono fun _ => And.right) h.tensorInv⟩

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Multiset ℂ}

lemma Fiber.HasEigen.ofSm {π : SmRep (MGL n K)} (h : π.HasSatake S) :
    π.fiber.HasEigen S :=
  fun L _ hx => h.hasEigen L.toLinearMap hx

private lemma to_sm {π : HilbRep (MGL n K)} (h : π.HasSatake S) :
    π.sm.HasSatake S where
  card := h.card
  hecke r hr {x} hx := by
    apply π.smVal_injective
    simp only [map_sum, map_smul, HilbRep.smVal_ρ]
    apply h.hecke _ hr
    exact fun g hg => congrArg π.smVal (hx g hg)

end

theorem Family.HasEigen.ofAuto [Satake.Law] {π : AutoFamily F n} (h : π.SphericalAE) :
    π.toFamily.HasEigen (satakeSeq π) := by
  filter_upwards [h] with v hv
  exact Fiber.HasEigen.ofSm (to_sm hv.laws.hasSatake)

end OAI.NumberTheory.Langlands.RS
