module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Locality
public import OAI.NumberTheory.Transcendence.Deep.Tray.Compare
import OAI.NumberTheory.Transcendence.Deep.Tray.CohLoc
import OAI.NumberTheory.Transcendence.Deep.Tray.FactorLoc

/-!
# Proofs of locality for U

Factor through the actual localization of U followed by a filtered
quasi-isomorphism; thus on cohomology it suffices to handle actual
localization, where it holds termwise.
-/

namespace OAI.NumberTheory.Transcendence.Tray.U

universe b u v u' v' r

public theorem ConstLocality.assemblyStep
    [Poincare.{max b u v}] [Poincare.{max b u' v'}] :
    ConstLocality.{b, u, v, u', v', r} := by
  constructor
  intro B P Q f g L R _ a p e M hl hp hs n
  let A := B.U L f
  let α := (base L f).constants.comp a
  let β := (base L g).constants.comp a
  let S := M.map (A.constants.subtype.comp α)
  have eq : S.map A.red0 = (M.map (constTo f a)).map (residue L f).ring := by
    ext
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, he⟩ => ⟨_, ⟨x, hx, rfl⟩, (constTo_compat ..).symm.trans he⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, he⟩ => ⟨_, ⟨x, hx, rfl⟩, (constTo_compat ..).trans he⟩⟩
  obtain ⟨D, j, k, hj, hk, h⟩ := factor_loc e ⟨hl, hp⟩ hs eq
    (φ := mapOver L p e) (map_under ..)
  let δ := j.constants.comp α
  let := cxScalar L f a
  let := cxScalar L g a
  let := D.scalar δ
  have w (x) : k.constants (δ x) = β x := by
    have hw : (mapOver L p e).comp (base L f) = base L g := map_base ..
    rw [← h] at hw
    exact congrArg (·.constants (a x)) hw
  have v (x) : j.constants (α x) = δ x := rfl
  exact Cx.Hom.H_localized_comp (j.linear v) (hj.localized_cx v rfl)
    (k.linear w) hk.qiso (congrArg (·.cx) h) (mapOver_linear L p e a) n

public theorem GrLocality.assemblyStep
    [Poincare.{max b u v}] [Poincare.{max b u' v'}] :
    GrLocality.{b, u, v, u', v'} := by
  constructor
  intro B P Q f g L p e M hl hp hs i n
  let A := B.U L f
  let α := (residue L f).ring
  let β := (residue L g).ring.comp p.ring
  let S := (M.map α).comap A.red0
  have eq : S.map A.red0 = M.map α :=
    Submonoid.map_comap_eq_of_surjective A.red_ring_surjective _
  obtain ⟨D, j, k, hj, hk, h⟩ := factor_loc e ⟨hl, hp⟩ hs eq
    (φ := mapOver L p e) (map_under ..)
  let δ := j.res.ring.comp α
  let := p.ring.toAlgebra
  let := scalarGr L f i
  let := scalarGr L g i
  let := (B.U L g).grScalar i β
  let := D.grScalar i δ
  have w (x) : (mapOver L p e).res.ring (α x) = β x := map_residue_ring ..
  have v (x) : j.res.ring (α x) = δ x := rfl
  have t (x) : k.res.ring (δ x) = β x := by
    rw [← w, ← h, Hom.comp_res]
    rfl
  have egr : (k.gr i).comp (j.gr i) = (mapOver L p e).gr i := by
    rw [← h]; exact (k.comp_gr j.toFrame i).symm
  let K := ((mapOver L p e).gr i).HLinear ((mapOver L p e).gr_semilinear (.id _) w i) n
  have : IsLocalizedModule M K :=
    Cx.Hom.H_localized_comp (j.gr_semilinear (.id _) v i) (hj.localized_gr v eq i)
      (k.gr_semilinear (.id _) t i) (hk.gr i) egr
      ((mapOver L p e).gr_semilinear (.id _) w i) n
  have : IsScalarTower P.A Q.A (((B.U L g).gr i).E n) := IsScalarTower.of_compHom ..
  have : IsLocalization M Q.A := hl
  exact (IsLocalizedModule.isBaseChange M Q.A K).isBC

end OAI.NumberTheory.Transcendence.Tray.U
