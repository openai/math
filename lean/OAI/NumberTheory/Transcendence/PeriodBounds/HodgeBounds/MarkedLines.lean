module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Markings on the punctured lines

Announcement/survey scope: HodgeBounds. *Arithmetic estimates* §§10,H.
Compare also IteratedPeriods.PuncturedLineVariation, where markings are via paths
rather than directly covering-space points. We will have a flat integral
system trivial on the marking space (not necessarily universal or connected).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set TopologicalSpace Function

/-- Archimedean family with markings; `Y` is a covering space. -/
structure MarkedLines (T : Type) [TopologicalSpace T] where
  /-- Lines minus punctures. -/
  dom : Opens (T × ℂ)
  /-- Arithmetic-generated vectors live here. -/
  aux : T → ℂ
  aux_cont : Continuous aux
  aux_mem (t : T) : (t, aux t) ∈ dom
  Y : Type
  [top : TopologicalSpace Y]
  loc : Y → dom
  cover : IsCoveringMap loc
  surj : Surjective loc

attribute [instance] MarkedLines.top

namespace MarkedLines
variable {T : Type} [TopologicalSpace T] (P : MarkedLines T)

def U (t : T) : Opens ℂ :=
  ⟨{z | (t, z) ∈ P.dom}, P.dom.2.preimage (continuous_const.prodMk continuous_id)⟩

theorem mem_U {t : T} {z : ℂ} :
    z ∈ P.U t ↔ (t, z) ∈ P.dom := Iff.rfl

theorem aux_mem_U (t : T) : P.aux t ∈ P.U t := P.aux_mem t

def co (y : P.Y) : T × ℂ := P.loc y
def base (y : P.Y) : T := (P.co y).1
def z (y : P.Y) : ℂ := (P.co y).2

lemma mem (y : P.Y) : (P.base y, P.z y) ∈ P.dom := (P.loc y).2

lemma exists_over {t : T} {z : ℂ} (h : (t,z) ∈ P.dom) :
    ∃ y, P.co y = (t,z) := by
  obtain ⟨y, hy⟩ := P.surj ⟨_, h⟩
  exact ⟨y, congrArg Subtype.val hy⟩

lemma continuous_co : Continuous P.co :=
  continuous_subtype_val.comp P.cover.continuous

lemma continuous_base : Continuous P.base := P.continuous_co.fst
lemma continuous_z : Continuous P.z := P.continuous_co.snd

lemma co_eq (y : P.Y) : P.co y = (P.base y, P.z y) := rfl

def fiber (t : T) : Set P.Y := {y | P.base y = t}

def landing : Set P.Y := {y | P.z y = P.aux (P.base y)}

lemma local_co : IsLocalHomeomorph P.co :=
  P.dom.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp P.cover.isLocalHomeomorph

/-- Hyperbolic lines, varying continuously without collisions.
No indexing of the punctures required by the core syntax. -/
def Punctured : Prop :=
  ∃ (D : Type) (_ : Finite D) (_ : Nontrivial D) (p : D → T → ℂ),
    (∀ d, Continuous (p d)) ∧
    (∀ t, Injective (fun d => p d t)) ∧
    ∀ t z, z ∈ P.U t ↔ ∀ d, z ≠ p d t

end MarkedLines
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
