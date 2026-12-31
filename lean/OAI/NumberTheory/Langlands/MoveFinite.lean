module

public import OAI.NumberTheory.Langlands.Proper
public import OAI.NumberTheory.Langlands.LocalArc

/-!
# Local parameters: moving finite places
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField _root_.Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

namespace LocalArc
variable {K}
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}

/-- The finite local presentation is respected by transport (up to inner on SU(2)).
Here we assert preservation of the two parts, not yet the upper ramification
filtration. -/
structure MovesFinite (b : LocalArc P Q) : Prop where
  weil_iff (z) : b.a.map z ∈ Set.range P.locW ↔ z ∈ Set.range Q.locW
  inner : ∃ c : SU2, ∀ u, b.a.map (Q.locSU u) = P.locSU (c * u * c⁻¹)

/-- Strict compatibility on the SU(2) factor. -/
@[expose] def StrictFinite (b : LocalArc P Q) : Prop :=
  ∀ u, b.a.map (Q.locSU u) = P.locSU u

end LocalArc

/-- Change of field at finite places: preservation of W-tilde and SU(2). -/
class FullLocalMoveFinite : Prop where
  transport {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {v : FinPlace F} {P : Prolong K ι v}
    {w : FinPlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) : b.MovesFinite

namespace LocalArc
variable {K} [FullLocalMoveFinite K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

theorem movesFinite : b.MovesFinite := FullLocalMoveFinite.transport b

variable [FullLocalBasic K]


/-- Map of extended Weil groups. -/
def mapW : Q.W →ₜ* P.W :=
  ContinuousMonoidHom.liftAlong P.locW (b.a.map.comp Q.locW)
    P.locW_isClosedEmbedding.isEmbedding (by
      rintro _ ⟨x, rfl⟩
      exact (b.movesFinite.weil_iff _).mpr ⟨x, rfl⟩)

lemma locW_mapW (x) : P.locW (b.mapW x) = b.a.map (Q.locW x) :=
  ContinuousMonoidHom.liftAlong_apply ..

lemma mem_range_mapW (x) :
    x ∈ Set.range b.mapW ↔ P.locW x ∈ Set.range b.a.map := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (b.locW_mapW y).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (b.movesFinite.weil_iff z).mp ⟨x, hz.symm⟩
    exact ⟨y, P.locW_injective ((b.locW_mapW y).trans hz)⟩

theorem mapW_isOpenEmbedding : IsOpenEmbedding b.mapW := by
  constructor
  · apply IsEmbedding.of_comp (map_continuous _) (map_continuous P.locW)
    rw [show P.locW ∘ b.mapW = b.a.map ∘ Q.locW from funext b.locW_mapW]
    exact b.a.map_isOpenEmbedding.isEmbedding.comp Q.locW_isClosedEmbedding.isEmbedding
  · rw [show Set.range b.mapW = P.locW ⁻¹' Set.range b.a.map from Set.ext b.mem_range_mapW]
    exact b.a.map_isOpenEmbedding.isOpen_range.preimage (map_continuous _)

theorem mapW_injective : Function.Injective b.mapW := b.mapW_isOpenEmbedding.injective

instance mapW_finiteIndex : b.mapW.toMonoidHom.range.FiniteIndex := by
  rw [show b.mapW.toMonoidHom.range =
    b.a.map.toMonoidHom.range.comap P.locW.toMonoidHom from Subgroup.ext b.mem_range_mapW]
  constructor
  rw [Subgroup.index_comap, Subgroup.relIndex]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- Map including SU(2), with the identity on SU(2). See `StrictFinite`. -/
@[expose] def mapFin : Q.W × SU2 →ₜ* P.W × SU2 :=
  b.mapW.prodMap (.id _)

lemma mapFin_apply (x) : b.mapFin x = (b.mapW x.1, x.2) := rfl

theorem mapFin_isOpenEmbedding : IsOpenEmbedding b.mapFin :=
  b.mapW_isOpenEmbedding.prodMap IsOpenEmbedding.id

theorem mapFin_injective : Function.Injective b.mapFin := b.mapFin_isOpenEmbedding.injective

omit [FullLocalBasic K] in
lemma locSU_mem_range (u) : P.locSU u ∈ Set.range b.a.map := by
  obtain ⟨c, hc⟩ := b.movesFinite.inner
  exact ⟨Q.locSU (c⁻¹ * u * c), by rw [hc]; group⟩

lemma mem_range_mapFin (x) :
    x ∈ Set.range b.mapFin ↔ P.locFin x ∈ Set.range b.a.map := by
  obtain ⟨y,u⟩ := x
  have he : P.locFin (y,u) = P.locW y * P.locSU u := by
    rw [P.locW_apply, P.locSU_apply, ← map_mul]
    simp
  rw [he]
  change _ ↔ _ ∈ b.a.map.toMonoidHom.range
  rw [b.a.map.toMonoidHom.range.mul_mem_cancel_right (b.locSU_mem_range u)]
  change _ ↔ P.locW y ∈ Set.range b.a.map
  rw [← b.mem_range_mapW]
  exact ⟨fun ⟨x,h⟩ => ⟨x.1, congrArg Prod.fst h⟩, by rintro ⟨x, rfl⟩; exact ⟨(x,u), rfl⟩⟩

instance mapFin_finiteIndex : b.mapFin.toMonoidHom.range.FiniteIndex := by
  rw [show b.mapFin.toMonoidHom.range =
    b.a.map.toMonoidHom.range.comap P.locFin.toMonoidHom from Subgroup.ext b.mem_range_mapFin]
  constructor
  rw [Subgroup.index_comap, Subgroup.relIndex]
  exact Subgroup.FiniteIndex.index_ne_zero

variable {b}

lemma StrictFinite.locFin_mapFin (h : b.StrictFinite) (x) :
    P.locFin (b.mapFin x) = b.a.map (Q.locFin x) := by
  have h' := congrArg₂ (· * ·) (b.locW_mapW x.1) (h x.2).symm
  rw [← map_mul] at h'
  simpa [mapFin_apply, Prolong.locW_apply, Prolong.locSU_apply, ← map_mul] using h'

end LocalArc
end OAI.NumberTheory.Langlands
