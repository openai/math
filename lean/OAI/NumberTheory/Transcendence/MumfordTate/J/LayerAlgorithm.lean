module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSearchSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerPowers
import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerObstruction
import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Eff.Arithmetic

/-! # Conclusion: openness and inertia generation -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Depth Layer Matrix Effective

namespace Layer

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {μ : Cochar n qbar}
  {d b : ℕ}

lemma upper (hg : G.Good) (h : LocalCerts G μ (exponent n) d b) (p : Nat.Primes) :
    slopeDim p (G.group ℤ_[p]) ≤ d := by
  obtain ⟨_,_,_,_,_,_,_,lc⟩ := h.all p
  rw [← lc.generic.rank, ← rank_slopeSpace]
  exact Submodule.finrank_mono (tangent_slope ((hg.isGroup_Zp p).coe.subset) lc.generic.equations)

def threshold (n : Type) [Fintype n] (b : ℕ) := max (max 10 (2 * Fintype.card n ^ 2)) b

lemma result (hg : G.Good) (h : LocalCerts G μ (exponent n) d b) :
    LayerResult G μ d (2 * exponent n) (threshold n b) where
  local_result rep ht p := by
    refine openness hg rep (upper hg h p) ?_
    obtain ⟨_,_,_,_,_,_,_,lc⟩ := h.all p
    rw [lc.generic.slope_eq hg rep _ (no_detection_slope rep ht lc), lc.generic.rank]
    refine tangent_slope ?_ lc.generic.equations
    rintro _ ⟨x,rfl⟩
    exact rep.localRep_mem p x
  inertia_result {_ _ p _} hp rep ht res rb := by
    unfold threshold at hp
    have deep : Deep p 1 := .inr ⟨le_rfl,by omega⟩
    refine generated hg rep res.toResidual deep (upper hg h p) ?_
    obtain ⟨_,_,_,_,_,_,_,_,lc,r⟩ := h.large p (by omega)
    rw [r.layer_eq (by omega) rep res rb _ (no_detection_layer (by omega) rep ht lc res.coprime),
      r.rank]
    exact tangent_layer deep (tangent_slope (rep.inertiaImage_subset p) lc.generic.equations)

end Layer

public theorem LayerAlgorithm.assemblyStep [CertSearch] : LayerAlgorithm where
  can := by
    eff_intro' n G μ hg
    eff_obtain t ht := CertSearch.can n G μ (exponent n) hg (exponent_pos n)
    · eff
    · eff
    · eff
    · unfold exponent Jordan.bound
      eff
    eff_use (t.1,2 * exponent n,threshold n t.2)
    · unfold threshold exponent Jordan.bound
      eff
    · exact result hg.toGood ht

end OAI.NumberTheory.Transcendence.MumfordTate.J
