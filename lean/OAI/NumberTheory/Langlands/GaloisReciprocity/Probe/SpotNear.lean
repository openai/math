module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ground
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.WeilSeparation
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.FRep.NoSmall

/-!
# Isolation of a spot by its global Galois projection
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup LocalWeil WeilDegree Set Filter Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)
    {X Y : FRep (QpBar ℓ) (AbsGal F)}

lemma gRead_one (v : FinPlace F) (w) : gRead ι 1 v w = 1 := by
  simp [gRead]

lemma gRead_tensor (v w) :
    gRead ι (X.tensor Y) v w = gRead ι X v w * gRead ι Y v w := by
  simp [gRead, div_mul_div_comm]

lemma aut_one [SatakeAPI K] : aut K e ι 1 = 1 := (Satake.one K e ι).aut_eq

lemma aRead_one [SatakeAPI K] (v w) : aRead K e ι 1 v w = 1 := by
  simp [aRead, aut_one, Param.locFin]

lemma lc_aRead (v : FinPlace F) : IsLocallyConstant (aRead K e ι X v) := by
  let P := ((aut K e ι X).locFin v).weilPart
  have hp := P.isContinuous_rep.openKer
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  filter_upwards [hp.eventually_eq w] with g hg
  change P.char _ / _ = P.char _ / _
  rw [← P.char_rep, FRep.char, hg]; rfl

variable {K e ι}

lemma Ground.aRead_tensor [PeriodRings] [LiftAPI K] [SatakeAPI K]
    (g : Ground K e ι) (hx : Cool ι X) (hy : Cool ι Y) (v w) :
    aRead K e ι (X.tensor Y) v w = aRead K e ι X v w * aRead K e ι Y v w := by
  simp [aRead, g.tensor hx hy, Param.locFin, div_mul_div_comm]

namespace Spot
variable (z : Spot F)

lemma n_pos : 0 < z.n := by have := z.neg; unfold n; omega

lemma degree : deg z.w = -(z.n : ℤ) := by
  rw [n, Int.toNat_of_nonneg (neg_nonneg.mpr z.neg.le), neg_neg]

lemma gal_ne_one : z.gal ≠ 1 := by
  rw [gal, placeGal, ← map_one z.v.loc.galMap, Ne]
  exact fun h => toGalois_ne_one z.neg.ne (z.v.toPlace.galMap_loc_injective h)


private lemma near_place (v : FinPlace F) {σ : AbsGal F}
    (hs : IsConj σ z.gal) (p : Set (LocalWeil v.Comp)) (hp : IsOpen p)
    (h : ∀ w : LocalWeil v.Comp, IsConj z.gal (placeGal v w) → w ∈ p) :
    ∀ᶠ g in 𝓝 σ, ∀ w, deg w = -(z.n : ℤ) → IsConj g (placeGal v w) → w ∈ p := by
  let c (a : LocalWeil v.Comp × AbsGal F) := a.2 * placeGal v a.1 * a.2⁻¹
  have hc : Continuous c :=
    (continuous_snd.mul (v.loc.galMap.continuous.comp
      ((toGalois _).continuous.comp continuous_fst))).mul continuous_snd.inv
  let bad := ({w | deg w = -(z.n : ℤ)} ∩ pᶜ) ×ˢ (univ : Set (AbsGal F))
  have hk : IsCompact bad :=
    ((isCompact_deg_eq _).inter_right hp.isClosed_compl).prod isCompact_univ
  have hn : σ ∉ c '' bad := by
    rintro ⟨⟨w,u⟩,⟨⟨-,hw⟩,-⟩,rfl⟩
    exact hw (h w (hs.symm.trans (isConj_iff.mpr ⟨u,rfl⟩).symm))
  filter_upwards [(hk.image hc).isClosed.isOpen_compl.mem_nhds hn] with g hg w hd hw
  obtain ⟨u,rfl⟩ := isConj_iff.mp hw.symm
  by_contra hnot
  exact hg ⟨(w,u), ⟨⟨hd,hnot⟩,trivial⟩, rfl⟩


variable (K e)

theorem proximity [PeriodRings] [Glass]
    {σ : AbsGal F} (hs : IsConj σ z.gal)
    (away : z.prime.val ≠ ℓ) (hx : Cool ι X) :
    ∀ᶠ g in 𝓝 σ, ∀ v : FinPlace F, v.p = z.prime →
      ∀ w, deg w = -(z.n : ℤ) → IsConj g (placeGal v w) →
        gRead ι X v w = z.geo ι X ∧ aRead K e ι X v w = z.spectral K e ι X := by
  refine (eventually_all_finite (FinPlace.finite_over F z.prime)).mpr ?_
  intro v (hp : v.p = _)
  refine near_place z v hs {w | _ ∧ _} ?_ ?_
  · have gg := Glass.glass hx (v := v) (hp.symm ▸ away)
    exact (gg.lc.isOpen_fiber _).inter ((lc_aRead K e ι v).isOpen_fiber _)
  · intro w hw
    obtain rfl := FinPlace.eq_of_isConj_loc z.neg.ne hw
    constructor
    · obtain ⟨a,ha⟩ := isConj_iff.mp hw
      rw [gRead, ← ha, FRep.char_conj]; rfl
    · obtain ⟨a,rfl⟩ := isConj_iff.mp (FinPlace.isConj_of_isConj_loc z.neg.ne hw)
      rw [aRead, Param.char_conj]; rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spot
