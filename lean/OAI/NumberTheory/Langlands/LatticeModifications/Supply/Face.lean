module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Width vectors supported in a face

Switching between finite coordinates and vectors over all color names.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

variable {R : Type*} [Semiring R] (F G : Face)

/-- Pack width coordinates on a face. -/
def pack : (Col → R) →ₗ[R] (F → R) where
  toFun x c := x c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_apply (x : Col → R) (c) : F.pack x c = x c := rfl

/-- Extension by zero from a face. -/
def extend : (F → R) →ₗ[R] (Col → R) where
  toFun x c := if h : c ∈ F then x ⟨c, h⟩ else 0
  map_add' _ _ := by
    funext c
    simp only [Pi.add_apply]
    split
    · rfl
    · exact (add_zero _).symm
  map_smul' _ _ := by
    funext c
    simp only [Pi.smul_apply]
    split
    · rfl
    · exact (smul_zero _).symm

theorem extend_apply (x : F → R) (c) :
    F.extend x c = if h : c ∈ F then x ⟨c, h⟩ else 0 :=
  rfl

theorem supports_extend (x : F → R) : F.supports (F.extend x) := by
  intro c hc
  rw [extend_apply, dite_eq_right hc]

@[simp] theorem extend_val (x : F → R) (c : F) : F.extend x c = x c := by
  rw [extend_apply, dite_eq_left c.property]

@[simp] theorem pack_extend (x : F → R) : F.pack (F.extend x) = x :=
  funext (F.extend_val x)

/-- Relabel across two faces, extending by zero then restricting. -/
def extendTo : (F → R) →ₗ[R] (G → R) := G.pack.comp F.extend

theorem extendTo_apply (x : F → R) (c : G) : F.extendTo G x c = F.extend x c := rfl

@[simp] theorem extendTo_self : F.extendTo F = (LinearMap.id : (F → R) →ₗ[R] _) :=
  LinearMap.ext (pack_extend F)

variable {F G} {x : Col → R}

theorem supports.extend_pack (h : F.supports x) : F.extend (F.pack x) = x := by
  funext c
  rw [extend_apply]
  split
  · rfl
  · exact (h c ‹_›).symm

theorem supports.extendTo_pack (h : F.supports x) (G) :
    F.extendTo G (F.pack x) = G.pack x :=
  congrArg G.pack h.extend_pack

theorem extend_extendTo (h : F ⊆ G) (x : F → R) :
    G.extend (F.extendTo G x) = F.extend x := by
  have h' : G.supports (F.extend x) :=
    fun c hc => F.supports_extend _ c (fun hc' => hc (h hc'))
  exact h'.extend_pack

theorem extendTo_comp (H : Face) (h : F ⊆ G) :
    (G.extendTo (R := R) H).comp (F.extendTo G) = F.extendTo H :=
  LinearMap.ext fun x => congrArg H.pack (extend_extendTo h x)

section order

variable [PartialOrder R]

theorem pack_mono (F : Face) : Monotone (F.pack (R := R)) :=
  fun _ _ h _ => h _

theorem extend_mono (F : Face) : Monotone (F.extend (R := R)) := by
  intro x y h c
  rw [extend_apply, extend_apply]
  split
  · exact h _
  · exact le_rfl

theorem extend_nonneg {x : F → R} (h : 0 ≤ x) : 0 ≤ F.extend x := by
  simpa only [map_zero] using F.extend_mono h

theorem extendTo_nonneg {x : F → R} (h : 0 ≤ x) : 0 ≤ F.extendTo G x :=
  fun _ => extend_nonneg h _

end order

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
