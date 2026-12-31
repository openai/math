module

public import OAI.NumberTheory.Langlands.Prolong
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.PlacePt.Transport

/-!
# Local arcs

Arcs compatible with specified points and carrying a compatible embedding
of the local fields; these give maps on stabilizers.
-/

public noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  {v : Place F} {w : Place E}

/-- Compatible transport along a field extension, locally and globally. -/
@[ext] structure LocalArc (P : Prolong K ι v) (Q : Prolong K ι' w) where
  a : MotionArc K ι ι'
  g : ClosureHom v.Comp w.Comp
  continuous : Continuous g.base
  square : g.comp P.loc = Q.loc.comp a.f
  carries : a.k ∈ PlacePt.transport Q.pt P.pt

namespace LocalArc

open Langlands

variable {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)

theorem map_mem_iff (z : ZF K ι') : b.a.map z ∈ P.D ↔ z ∈ Q.D := by
  unfold Prolong.D
  rw [PlacePt.mem_DF, MotionArc.subtype_map, PlacePt.conj_mem_D_iff b.carries]
  rfl

/-- Map on stabilizers. -/
def map : Q.D →ₜ* P.D :=
  (b.a.map.comp Q.D.subtypeₜ).codRestrict _ (fun z => (b.map_mem_iff _).mpr z.2)

@[simp] lemma coe_map (z : Q.D) : (b.map z : ZF K ι) = b.a.map z := by rfl

theorem mem_range_map (z : P.D) :
    z ∈ Set.range b.map ↔ (z : ZF K ι) ∈ Set.range b.a.map := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, (b.map_mem_iff y).mp (hy.symm ▸ z.2)⟩, Subtype.ext hy⟩

theorem map_isOpenEmbedding : IsOpenEmbedding b.map := by
  constructor
  · exact IsEmbedding.of_comp (g := Subtype.val) b.map.continuous continuous_subtype_val
      (b.a.map_isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal)
  · have : Set.range b.map = Subtype.val ⁻¹' Set.range b.a.map :=
      Set.ext b.mem_range_map
    rw [this]
    exact b.a.map_isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

theorem map_injective : Function.Injective b.map := b.map_isOpenEmbedding.injective

theorem range_map :
    b.map.toMonoidHom.range =
      b.a.map.toMonoidHom.range.subgroupOf P.D.toSubgroup :=
  Subgroup.ext b.mem_range_map

instance map_finiteIndex : b.map.toMonoidHom.range.FiniteIndex := by
  rw [range_map]
  exact Subgroup.instFiniteIndex_subgroupOf _ _

@[expose] section

/-- Identity local arc. -/
@[simps] def id (P : Prolong K ι v) : LocalArc P P :=
  ⟨.id K ι, .id v.Comp, continuous_id, rfl, PlacePt.one_mem_transport P.pt⟩

variable {L : Type} [Field L] [NumberField L]
  {ι'' : ClosureHom ℚ L} {u : Place L} {R : Prolong K ι'' u}

/-- Composition of local arcs. -/
@[simps] def comp (c : LocalArc Q R) (b : LocalArc P Q) : LocalArc P R :=
  ⟨c.a.comp b.a, c.g.comp b.g, c.continuous.comp b.continuous, by
    rw [ClosureHom.comp_assoc, b.square, ← ClosureHom.comp_assoc, c.square,
      ClosureHom.comp_assoc]; rfl,
    PlacePt.mul_mem_transport b.carries c.carries⟩

@[simp] lemma id_map : (id P).map = .id _ := by
  apply ContinuousMonoidHom.ext
  intro z
  exact Subtype.ext (by simp)

lemma comp_map (c : LocalArc Q R) (b : LocalArc P Q) :
    (c.comp b).map = b.map.comp c.map := by
  apply ContinuousMonoidHom.ext
  intro z
  exact Subtype.ext (by simp [MotionArc.comp_map])

end

end LocalArc

end OAI.NumberTheory.Langlands
