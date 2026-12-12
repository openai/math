module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.Groups.Separation.Trace
import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.Tactic.Group

/-!
# Pairwise étale/crystalline matching suffices for Frobenius classes

Here the match is of semisimple parts up to conjugation by H, including
after applying any field automorphism of ℂ on the crystalline side. We
also include orbit closedness. The orbit conclusion follows (in either
of the two settings in theorem G).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups RSys Matrix Set Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
  {K : IntermediateField ℚ ℂ}

/-- The H-orbit of the semisimple part of g. -/
def ssOrbit (H : Subgroup (GL n ℂ)) (g : GL n ℂ) : Set (GL n ℂ) :=
  (fun h => h * ssPart g * h⁻¹) '' (H : Set (GL n ℂ))

def Paired (X : Sys K n) (φ : Phi) (H : Subgroup (GL n ℂ)) (p : Nat.Primes) : Prop :=
  ∀ ι ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K ι σ →
    ZClosed (ssOrbit H (X.rho ℓ σ)) ∧
    ∀ τ, SSConj H (X.rho ℓ σ) (twist τ (X.crBetti φ p ι))

variable {H : Subgroup (GL n ℂ)}

lemma locus_eq (E : Type) [Field E] [Algebra E ℂ] (s : Set (GL n ℂ)) :
    relationLocus E s = zClosureOver E s :=
  Set.ext fun _ =>
    (zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries).symm

lemma twist_ssPart (σ : GalC) (g : GL n ℂ) :
    twist σ (ssPart g) = ssPart (twist σ g) := by
  rw [twist_gl_eq_map, twist_gl_eq_map, ssPart_map]

lemma ssOrbit_conj {g x h} (hx : x ∈ ssOrbit H g) (hh : h ∈ H) :
    h * x * h⁻¹ ∈ ssOrbit H g := by
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨_, H.mul_mem hh hk, by beta_reduce; group⟩

lemma ssOrbit_eq {g g'} (h : SSConj H g g') :
    ssOrbit H g = ssOrbit H g' := by
  have inc {a b} (hab : SSConj H a b) : ssOrbit H b ⊆ ssOrbit H a := by
    rintro _ ⟨k, hk, rfl⟩
    exact ssOrbit_conj hab hk
  exact (inc h.symm).antisymm (inc h)

lemma rationalOrbit (hz : ZClosed (H : Set (GL n ℂ))) (hd : DefinedOver ℚ (H : Set (GL n ℂ)))
    {g c : GL n ℂ} (hc : ZClosed (ssOrbit H g)) (hp : ∀ τ, SSConj H g (twist τ c)) :
    RationalOrbit H (ssOrbit H g) := by
  have he : SSConj H g c := by simpa only [one_twist] using hp 1
  have hQ : DefinedOver ℚ (ssOrbit H g) := by
    intro τ hτ x hx
    rw [ssOrbit_eq he] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [twist_mul, twist_mul, twist_ssPart, twist_inv]
    exact ssOrbit_conj (hp τ) (hd _ hτ hk)
  refine ⟨(locus_eq ..).trans (hc.zClosureOver_eq hQ),
    fun _ hx _ => ssOrbit_conj hx,
    hc.exists_isRationalPoint (hQ.of_rat _) ⟨_, SSConj.refl H g⟩, ?_⟩
  intro E _ _ _ x y hx hy rx ry
  let s := {k | k ∈ H ∧ k * x * k⁻¹ = y}
  have cs : ZClosed s :=
    hz.inter (((regular_id.mul regular_const).mul regular_id.inv).zClosed_eq regular_const)
  have ds : DefinedOver E s := by
    rintro τ hτ k ⟨hk, heq⟩
    refine ⟨hd _ (.rat τ) hk, ?_⟩
    simpa only [twist_mul, twist_inv, rx _ hτ, ry _ hτ] using congrArg (twist τ) heq
  have ns : s.Nonempty := by
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', hk', rfl⟩ := hy
    exact ⟨_, H.mul_mem hk' (H.inv_mem hk), by group⟩
  obtain ⟨k, ⟨hk, heq⟩, rk⟩ := cs.exists_isRationalPoint ds ns
  exact ⟨_, hk, rk, heq⟩

variable [NumberField K] {X : Sys K n} {φ : Phi} {p : Nat.Primes}

omit [NumberField K] in
lemma Paired.matching (hp : Paired X φ H p)
    {ι} {ℓ} (hℓ : ℓ ≠ p) {σ} (hσ : IsGeoFrobK K ι σ) :
    SSConj H (X.rho ℓ σ) (X.crBetti φ p ι) := by
  simpa only [one_twist] using (hp ι ℓ hℓ σ hσ).2 1

variable [StructureTheory]

private lemma pairedToClass {L : IntermediateField ℚ ℂ}
    (hp : Paired X φ H p) (hz : ZClosed (H : Set (GL n ℂ)))
    (hd : DefinedOver ℚ (H : Set (GL n ℂ))) (hle : H ≤ X.group)
    (htor : relationLocus L {X.P} = {q | X.P⁻¹ * q ∈ H})
    (hfix : ∀ κ, Fixes (φ.over K p κ) K)
    (ι)
    (bridge : ∀ κ, SamePlace L ι κ → ∀ ℓ σ, IsGeoFrobK K κ σ →
      ∃ τ, IsGeoFrobK K ι τ ∧ SSConj H (X.rho ℓ σ) (X.rho ℓ τ)) :
    X.HasFrobeniusClass φ p ι L H := by
  obtain ⟨l, hl⟩ := exists_ne p
  obtain ⟨α, hα⟩ := exists_geoFrobK K ι
  refine ⟨ssOrbit H (X.rho l α), ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hk' := hle hk
    exact X.group.mul_mem (X.group.mul_mem hk'
      (X.zClosed_group.theory.ssPart_mem (X.rho_mem_group l α))) (X.group.inv_mem hk')
  · obtain ⟨hc, h⟩ := hp ι l hl α hα
    exact rationalOrbit hz hd hc h
  intro κ hκ
  have het (ℓ) (hℓ : ℓ ≠ p) (σ) (hσ : IsGeoFrobK K κ σ) :
      SSConj H (X.rho l α) (X.rho ℓ σ) := by
    obtain ⟨τ, hτ, ht⟩ := bridge κ hκ ℓ σ hσ
    exact (hp.matching hl hα).trans (ht.trans (hp.matching hℓ hτ)).symm
  rw [htor]
  refine ⟨het, fun q hq => ?_⟩
  let b := (X.P⁻¹ * q)⁻¹
  have hb : b ∈ H := H.inv_mem hq
  rw [show q⁻¹ * X.cr φ p κ * q = b * X.crBetti φ p κ * b⁻¹ by unfold b crBetti; group]
  obtain ⟨σ, hσ⟩ := exists_geoFrobK K κ
  exact ⟨X.group.mul_mem (X.group.mul_mem (hle hb)
    (X.crBetti_mem_group _ _ _ (hfix κ))) (X.group.inv_mem (hle hb)),
    ((het l hl σ hσ).trans (hp.matching hl hσ)).trans (SSConj.conj _ hb)⟩

open Filter in
lemma paired_classes (hφ : φ.Valid) (hc : X.ComparisonResults)
    (coarse : ∀ᶠ p in cofinite, Paired X φ X.group p)
    (refined : ∀ᶠ p in cofinite, Paired X φ (X.mt RI.hod) p) :
    X.FrobeniusClasses φ := by
  constructor
  · obtain ⟨q, hq, hr⟩ := (zClosed_zClosureOver (s := {X.P}) (K := qbar)).exists_isRationalPoint
      definedOver_zClosureOver ⟨_, subset_zClosureOver (mem_singleton _)⟩
    rw [hc.period.generic_qbar] at hq
    rw [← hc.period.locus, hc.period.generic, ← hc.period.locus_qbar, hc.period.generic_qbar]
    exact ⟨q, X.mt_le_group _ hq, hq, hr⟩
  filter_upwards [coarse, refined, hφ K] with p hp hm hf ι
  constructor
  · refine pairedToClass hp X.zClosed_group X.definedOver_group le_rfl
      (hc.period.locus.symm.trans hc.period.generic) hf _ ?_
    intro κ hκ ℓ σ hσ
    obtain ⟨g, hg⟩ := hκ.isGeoFrobK
    refine ⟨_, (hg _).mp hσ, ?_⟩
    change SSConj _ _ (hc.etale.rhoHom ℓ _)
    rw [map_mul, map_mul, map_inv]
    exact SSConj.conj _ (X.rho_mem_group ℓ g)
  · exact pairedToClass hm (X.zClosed_mt _) (X.definedOver_mt _) (X.mt_le_group _)
      (hc.period.locus_qbar.symm.trans hc.period.generic_qbar) hf _ fun _ hκ _ _ hσ =>
      ⟨_, (isGeoFrobK_iff_of_samePlace hκ _).mpr hσ, SSConj.refl ..⟩

end OAI.NumberTheory.Transcendence.MumfordTate.F
