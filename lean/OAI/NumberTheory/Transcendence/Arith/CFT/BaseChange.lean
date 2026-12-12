module

public import OAI.NumberTheory.Transcendence.Arith.CFT.FrobMatch
public import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeNorm
public import OAI.NumberTheory.Transcendence.Arith.Local.GalLift

/-!
# Match is stable under base change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {χ : GalChar K}
  {ψ : Hecke K} {i : K →+* L} {σ : GQ}

lemma FrobMatch.pull {p : ℕ} [Fact p.Prime] (hi : GalLift σ i) (ι : qbar →+* Qpbar p)
    (h : FrobMatch χ ψ (ι.comp σ.toRingHom)) :
    FrobMatch (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) ι := by
  intro g hg x hx
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hv := hi.comap_finPlace ι
  change χ (hi.pull g) = _
  rw [show g = (resK L ι s)⁻¹ by simp [he], map_inv, hi.pull_resK,
    Hecke.component_baseChange ψ ((comap_fin ..).trans (congrArg fin hv))]
  have hc : resCard L ι =
      resCard K (ι.comp σ.toRingHom) ^ (finPlace L ι).relF i := by
    rw [resCard_eq_absNorm, resCard_eq_absNorm]
    exact FinPlace.absNorm_relF hv
  rw [hc] at hs
  exact h.at_frob_pow' (g := Subgroup.inclusion (hi.localGal_le ι) s) (n := (finPlace L ι).relF i)
    -- explicit rewrite: avoid expensive kernel comparison of localGal groups
    (by rw [Subgroup.coe_inclusion]; exact hs)
    (by rw [FinPlace.ord_normMap, hx, mul_one])

lemma Match.pull (h : Match χ ψ) (hi : GalLift σ i) :
    Match (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) := by
  rw [match_iff_frobMatch] at h ⊢
  filter_upwards [h] with p hp ι
  exact FrobMatch.pull hi ι (hp _)

lemma Match.baseChange (h : Match χ ψ) (hi : K ≤ L) :
    Match (χ.baseChange hi) (ψ.baseChange (inc hi)) := by
  convert h.pull (GalLift.one hi) using 1
  refine Char.ext fun g => ?_
  change χ (Subgroup.inclusion (GK_antitone hi) g) = χ ((GalLift.one hi).pull g)
  rw [GalLift.pull_one]

lemma GalChar.hecke_baseChange [Reciprocity] (χ : GalChar K) (hi : K ≤ L) :
    (χ.baseChange hi).hecke = χ.hecke.baseChange (inc hi) :=
  (match_iff ..).mp (χ.match_hecke.baseChange hi)

lemma Match.trivial_norm (h : Match χ ψ) (hi : K ≤ L) (hk : GKrel K L ≤ χ.ker) :
    (Idele.normMap (inc hi)).range ≤ ψ.ker := by
  have he : χ.baseChange hi = 1 :=
    Char.ext fun g => hk (show Subgroup.inclusion (GK_antitone hi) g ∈ GKrel K L from g.prop)
  exact (ψ.baseChange_eq_one _).mp ((h.baseChange hi).eq_right (he.symm ▸ Match.one))

end OAI.NumberTheory.Transcendence.Arith.CFT
