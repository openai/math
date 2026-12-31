module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Grounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatrolAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PatrolPiece
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Reading a successful patrol in wall coordinates

Auxiliary lemmas on the interpretations per `PatrolStation` and `PatrolAtlas`.
Specialization of the bounded pieces, volumes, and (for the labels at an arithmetic scope)
the plaque geometry.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open _root_.MeasureTheory Wall Set

namespace PatrolUse

open Topology.Langlands

variable (R : Roster)

lemma piece {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F) (a) :
    BoundedPiece R.JAll (lot C a) :=
  lot_bounded C J.compact_bounded a

lemma piece_exhaust {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F) (x : C.Strings) :
    ∃ a, x ∈ lot C a := by
  choose a h using fun i => (x i).exists_bounded
  exact ⟨a,h⟩

abbrev compactForm : Subgroup R.JAll := Subgroup.pi univ (fun _ => J.unit ..)

structure UnitLaw : Prop where
  valid : R.Valid
  compact_open : IsCO (compactForm R)
  one : R.Haar (compactForm R : Set R.JAll) = 1
  haar : R.Haar.IsHaarMeasure
  right : R.Haar.IsMulRightInvariant

lemma unitLaw : UnitLaw R := by
  let := J.haveValid
  have co : IsCO (J.unit .. : Subgroup R.J) := J.Valid.co
  refine ⟨inferInstance,⟨?_,?_⟩,?_,inferInstance,inferInstance⟩
  · exact isCompact_univ_pi (fun _ => co.isCompact)
  · exact isOpen_set_pi (Set.toFinite _) (fun _ _ => co.isOpen)
  · rw [compactForm,Subgroup.coe_pi,Roster.Haar,Measure.pi_pi]
    simp [Ground.Haar,J.Valid.one]

lemma denom (K : Subgroup R.JAll) (hK : IsCO K) : 0 < R.Haar.real K := by
  let := (unitLaw R).haar
  exact ENNReal.toReal_pos (hK.isOpen.measure_pos _ ⟨1,K.one_mem⟩).ne'
    hK.isCompact.measure_ne_top

lemma station_area (K : Subgroup R.JAll) (s : R.JAll ⧸ K) :
    R.Haar {g | QuotientGroup.mk g = s} = R.Haar K := by
  let := (unitLaw R).haar
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective s
  exact (congrArg R.Haar (Set.ext fun _ => eq_comm.trans QuotientGroup.eq)).trans
    (measure_preimage_mul _ g⁻¹ (K : Set R.JAll))

lemma markings {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {X : Type} (A : Patrol P X) : Nonempty (Assign A) := inferInstance

end PatrolUse

open MGL Plaque

open MulOpposite in
lemma Folio.transport
    {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D] [Group H]
    [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
    [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
    {G : Geo J D H} (ok : G.OK)
    {X : Type} [MulAction J X] (L : Folio G X)
    {d d' : D} {g : J} (h : G.Blur (op g • d) d')
    {x : X} (t : x ∈ L.offers d') :
    g • x ∈ L.offers d := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨i,k,⟨y,m,b⟩,z,hz,rfl⟩ := t
  rw [← ok.blur_smul] at b
  refine ⟨i,g*k,⟨y,m,?_⟩,z,hz,mul_smul ..⟩
  rw [op_mul,mul_smul]
  exact ok.blur_equivalence.trans ⟨v,rfl⟩ b


variable [HaveLocale] {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I]

theorem WallTest.HasList.arch
    {X : Type} [SMul (I → l.J) X] {ξ ε c d j} :
    letI := l.action
    letI := piAction l.J (AutoSpace S.n F) I
    ∀ (T : WallTest (l.setting I).plaques X),
    (∀ r, T.wt r = (l.setting I).plaques.μ r.S / (l.roster I).Haar.real r.K) →
    T.HasList ξ ε c d j →
    ∃ L : Folio (l.geometry.pi I) X, T.FolioWorks ξ ε c d j L := by
  let := l.action
  let := piAction l.J (AutoSpace S.n F) I
  obtain ⟨ok,m⟩ := grounding_pi l I
  intro T weight h
  refine h.folio ok (fun s => (m.large s).mp) ?_
  intro r
  rw [weight,m.μ]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
