module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Liftable
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.MTProj
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization

/-!
# Arch comparison via liftability

`Liftable.archComparison`: all assertions over algebraic extensions of ℚ,
using comparison on the geometric class over number fields.
-/

namespace OAI.NumberTheory.Transcendence

open Matrix MumfordTate Groups

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : RSys K HT n} {geo : GeoPred}


namespace Groups.RSys

public lemma ArchComparison.group_le_normalizer_mt (h : X.ArchComparison) :
    X.group ≤ Subgroup.normalizer (X.mt id) := by
  rw [h.mt_eq]
  exact Subgroup.le_normalizer.trans (normalizer_le_normalizer_zIdentityComponent _)

public lemma ArchComparison.transport_self (h : X.ArchComparison) {σ : GalC} (hσ : Fixes σ K)
    {ι : Type*} [IsEmpty ι] (c : ι → GL n ℂ) :
    Transport σ X X c (X.mt id) (X.mt id) where
  conj a := (Subgroup.mem_normalizer_iff.mp
    (h.group_le_normalizer_mt (X.jump_mem_group hσ)) a).symm
  twists τ := h.twists (X.jump_mem_group hσ) τ
  coset i := isEmptyElim i

lemma generic_aux (hk : K ≤ qbar) {X : Sys ⊥ n} (hx : geo ⊥ X)
    (hc : ComparisonAll geo) (hd : GeoClosed geo) :
    (X.restrict K RI.hod).Generic := by
  have : Algebra.IsAlgebraic ℚ K := (le_algebraicClosure_iff ..).mp hk
  obtain ⟨E, _, he⟩ := exists_zClosureOver_finite ℚ K {X.P}
  let L := E.map K.val
  have hlk : L ≤ K := fun _ ⟨x, _, e⟩ => e ▸ x.prop
  have : FiniteDimensional ℚ L :=
    .of_surjective _ (E.equivMap K.val).toLinearEquiv.surjective
  have : NumberField L := NumberField.of_module_finite ℚ _
  apply (generic_iff_subset _).mpr
  rw [restrict_P, ← he]

  let Y : Sys L n := X.base bot_le
  refine (Y.torsor_restrict_subset hlk RI.hod).trans ?_
  rw [← (hc Y (hd.base hx bot_le)).generic]
  apply zClosureOver_anti_range
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, ⟨x, x.prop, rfl⟩⟩, rfl⟩

end Groups.RSys

namespace MumfordTate

public lemma Liftable.archComparison {t : Sys ⊥ Unit}
    (hk : K ≤ qbar) (hx : Liftable geo K X)
    (hc : ComparisonAll geo)
    (hb : G.Basic geo t)
    (ht : t.restrict ⊥ RI.hod = archTate ⊥) :
    X.ArchComparison := by
  obtain ⟨m, Y, hy, hs⟩ := hx
  let Z := Y.restrict K RI.hod
  let p : X.GeneratedBy Z := hs.generatedBy
  have hy' := hc Y hy
  have hw := hb.weights Y hy
  have hle : Z.group ≤ Y.group := Y.group_restrict_le bot_le RI.hod
  have hz : zIdentityComponent Z.group = zIdentityComponent Y.group :=
    zIdentityComponent_eq_of_le hle (hy'.mt_eq.ge.trans (Z.mt_le_group id))
  have he := p.mt_eq_of (h := id) (hy'.mt_eq.trans hz.symm)
  refine {
    weights := (hw.restrict bot_le (h' := id) rfl).subquotient hs
    polarizable := ?_
    mt_eq := he
    generic := p.generic (RSys.generic_aux hk hy hc hb.toGeoClosed)
    twists := ?_
    group_eq_of_qbar := by
      rintro rfl
      exact p.group_eq_mt_of hy'.group_restrict_qbar
  }
  · intro w h
    obtain ⟨a, A, ha, haw, hs⟩ := hs.exists_pure hw.weights bot_le (by rfl) h
    refine .subquotient ?_ hs
    have hp := hb.polarizable A ((hb.tens ⊥).subquotient hy ha) w haw
    rw [show archTate K = (archTate ⊥).restrict K id from rfl, ← ht]
    exact hp.restrict bot_le

  · intro g hg τ
    rw [← p.range_rep] at hg
    obtain ⟨z, rfl⟩ := hg
    have e : twist τ (p.rep z) = p.rep ⟨_, Z.definedOver_group τ (.rat τ) z.prop⟩ :=
      p.rationalOn_rep τ (.rat τ) z z.prop _
    rw [he, e, ← map_inv, ← map_mul]
    exact p.rep_mem_zIdentityComponent _ (hz.ge (hy'.twists (hle z.prop) τ))

end MumfordTate
end OAI.NumberTheory.Transcendence
