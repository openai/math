module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.Plaques.Stone
import OAI.NumberTheory.Langlands.LatticeModifications.FrameOrigin.Origin

/-!
# Equivariant choice of frame on synthetic labels

One continuous integral frame per label, normalized in lockstep
with the change of label. Canonical relative to a chosen frame at
one label in each level orbit.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set

variable {R : Roster}

open MulOpposite

@[ext]
structure Setting.Compass (D : Setting R) where
  aim : D.plaques.Stone → R.JAll
  mem (d) : aim d ∈ R.JBox
  continuous : Continuous aim
  smul (d) (j) : j ∈ R.JBox → aim (op j • d) = aim d * j

namespace Setting.Compass

open Topology.Langlands

variable {D : Setting R}

lemma aim_eq_iff (c : D.Compass) (d) (j) (hj : j ∈ R.JBox) :
    c.aim d = j ↔ c.aim (op j⁻¹ • d) = 1 := by
  rw [c.smul d _ (R.JBox.inv_mem hj), mul_inv_eq_one]

/-- Turn a label to the base frame. -/
def north (c : D.Compass) (d) := op (c.aim d)⁻¹ • d

lemma aim_north (c : D.Compass) (d) : c.aim (c.north d) = 1 :=
  (c.aim_eq_iff _ _ (c.mem _)).mp rfl

lemma north_smul (c : D.Compass) (d) (j) (hj : j ∈ R.JBox) :
    c.north (op j • d) = c.north d := by
  rw [north,north,c.smul d j hj,← mul_smul,← op_mul,mul_inv_rev,
    mul_inv_cancel_left]

lemma continuous_north (c : D.Compass) : Continuous c.north :=
  (continuous_op.comp (c.continuous.inv)).smul continuous_id

private lemma color_obstacle (L : Subgroup R.JAll) (S : Set R.JAll)
    (hc : D.plaques.Colorable L S) (d : D.plaques.Stone)
    (j : R.JAll) (hj : j ∈ S) : op j • d ≠ d := by
  obtain ⟨n,U,hU,-,all⟩ := hc
  let V (i) := D.plaques.extend (U i)
  have vc (i) : IsClopen (V i) := D.plaques.clopen_extend (hU i).1
  have mp (i) : D.plaques.diagram ⁻¹' V i = U i :=
    D.plaques.diagram_preimage_extend (hU i).1
  have hd : d ∈ ⋃ i, V i := by
    apply closure_minimal (s := range D.plaques.diagram) _
      (isClosed_iUnion_of_finite (fun i => (vc i).isClosed))
      (D.plaques.denseRange_diagram d)
    rintro _ ⟨x,rfl⟩
    change x ∈ D.plaques.diagram ⁻¹' ⋃ i,V i
    simp only [preimage_iUnion,mp,all,mem_univ]

  obtain ⟨i,di⟩ := mem_iUnion.mp hd
  intro e
  obtain ⟨x,h₁,h₂⟩ := D.plaques.denseRange_diagram.exists_mem_open
    (s := ((op j • ·) ⁻¹' V i) ∩ V i)
    (((vc i).isOpen.preimage (continuous_const.smul continuous_id)).inter (vc i).isOpen)
    ⟨d,show op j • d ∈ V i from e.symm ▸ di,di⟩
  change op j • D.plaques.diagram x ∈ V i at h₁
  rw [← D.plaques.diagram_smul] at h₁
  exact disjoint_left.mp ((hU i).2.2 j hj)
    (show x ∈ U i by rwa [← mp])
    (show op j • x ∈ U i by rwa [← mp])

lemma exists_compass [R.Valid] (h : D.Portrait) : Nonempty D.Compass := by
  let : CompactSpace R.JBox := isCompact_iff_compactSpace.mp R.JBox_co.isCompact
  let m (d : D.plaques.Stone) (j : R.JBox) := op j.val • d
  have free (d) (j) : m d j = d → j = 1 := by
    intro e
    by_contra hj
    have hj' : j.val ≠ 1 := fun h => hj (Subtype.ext h)
    obtain ⟨L,hL,Lsub⟩ := exists_isCO_le
      (isClosed_singleton.isOpen_compl.mem_nhds
        (show 1 ∈ ({j.val}ᶜ : Set R.JAll) from Ne.symm hj'))
    exact color_obstacle L _
      (h L hL _ R.JBox_co.isCompact
        (fun _ hx i => R.pitch_compact_coord R.JBox_co.isCompact hx i))
      d j.val ⟨j.2,fun hj => Lsub hj rfl⟩ e

  let : SecondCountableTopology R.JBox :=
    inferInstanceAs (SecondCountableTopology ↥(R.JBox : Set R.JAll))
  obtain ⟨f,c,v⟩ := FrameOrigin.coordinate (m := m)
    (fun x j k => (mul_smul (op k.val) (op j.val) x).symm)
    ((continuous_op.comp (continuous_subtype_val.comp continuous_snd)).smul continuous_fst)
    free
  exact ⟨⟨fun d => (f d).val, fun d => (f d).property,
    continuous_subtype_val.comp c,
    fun d j hj => congrArg Subtype.val (v d ⟨j,hj⟩)⟩⟩

end Setting.Compass

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
