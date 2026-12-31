module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelGeometryAPI
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
import OAI.NumberTheory.Langlands.Intrinsic

/-!
# Orbit rules at any stage

Stabilizers surject by the contact map. A common stabilizer specializes
to large primes, giving separation.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.Filter _root_.Topology

variable [HaveLevelContact]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L M : T.Level}

lemma lift_stab (h : L ≤ M) (v e) (z : L.Z) (hz : z ≠ 1)
    (fix : z • L.compactPt v e = L.compactPt v e) :
    ∃ u, u • M.compactPt v e = M.compactPt v e ∧ TimeGroup.map (projOfLE h) u = z := by
  have mem := ((L.compactPt v e).good_contact.support hz).mpr fix
  rw [contact_map h] at mem
  exact (((M.compactPt v e).good_contact.push _).support hz).mp mem

variable [HavePrimeDistribution] (L)

lemma common_stab (z : L.Z) (fix : ∀ x : L.CompactPt, z • x = x)
    (ht : z.1.toAdd = 0) : z = 1 := by
  by_contra n
  have nz : z.2 ≠ 1 := fun h => n (Prod.ext ht h)
  have hv : {k : T.K | L.proj k ≠ z.2} ∈ 𝓝 1 :=
    (isOpen_ne_fun L.proj.continuous continuous_const).mem_nhds (by simpa using nz.symm)
  obtain ⟨p, hp⟩ := (FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
    (eventually_goodPrime hv)).exists
  let e : (B.compact (some p)).Eval := Classical.ofNonempty
  let χ := (full (T:=T)).compactPt (some p) e
  have hx : PlacePt.rational (K := T.K) χ = FinPlace.ratEquiv.symm p :=
    (PlacePt.rational_eq_label _).trans (congrArg Place.ratEquiv.symm
      (label_compactPt (L:=full) _ _))
  obtain ⟨⟨t, k⟩, hz, eq⟩ := lift_stab L.le_full (some p) e z n (fix _)
  obtain rfl : t = 1 := (congrArg Prod.fst eq).trans ht
  exact hp χ hx k hz (congrArg Prod.snd eq)

theorem orbitRules : L.ground.OrbitRules where
  t2 := inferInstance
  second := inferInstance
  continuous := inferInstance
  surjective := CompactPt.label_surjective
  compact := CompactPt.isCompact_label
  open_fiber := CompactPt.isOpen_label
  place_eq := CompactPt.label_eq
  separates := L.common_stab
  time_infinite χ h t := by
    change CompactPt.label χ = _ at h
    apply (CompactPt.times χ t).mp
    rw [h]; trivial
  time_finite χ p h t := by
    change CompactPt.label χ = _ at h
    refine (CompactPt.times χ t).symm.trans ?_
    rw [h, Place.ratEquiv_symm_some, Place.finite_times, FinPlace.q_rat]
    change t ∈ AddSubgroup.zmultiples (Real.log
      ((FinPlace.ratEquiv (FinPlace.ratEquiv.symm p)).val : ℝ)) ↔ _
    rw [Equiv.apply_symm_apply, AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]


