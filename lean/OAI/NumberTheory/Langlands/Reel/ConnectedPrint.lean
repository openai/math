module

public import OAI.NumberTheory.Langlands.Reel.Develop
public import OAI.NumberTheory.Langlands.Reel.Tint
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Connected print test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Matrix Set

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Trace is compatible with a connected quotient. -/
def Linked (χ : G → ℂ) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (π : G → Z),
    Continuous π ∧ IsConnected (range π) ∧ ∀ g h, π g = π h → χ (g⁻¹*h) = χ 1


lemma Linked.transfer [CompactSpace G] {χ : G → ℂ} (v : Linked χ)
    {Y : Type} [TopologicalSpace Y] [Zero Y] {f : G → Y}
    (c : Continuous f) (e : ∀ g h, χ (g⁻¹*h) = χ 1 → f g = f h) :
    IsConnected (range f) := by
  obtain ⟨Z,t,z,π,p,r,a⟩ := v
  obtain ⟨b,u,_⟩ := descend (rangeFactorization π) f
    (fun g h m => e g h (a g h (congrArg Subtype.val m)))
  have eq : b ∘ rangeFactorization π = f := funext u
  have q := p.rangeFactorization.isClosedMap.isQuotientMap p.rangeFactorization
    rangeFactorization_surjective
  rw [← eq,range_comp,q.surjective.range_eq,image_univ]
  have := isConnected_iff_connectedSpace.mp r
  exact isConnected_range (q.continuous_iff.mpr (eq.symm ▸ c))

open scoped ComplexOrder in
lemma matrix_test {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (u : Aᴴ * A = 1) (e : A.trace = (1 : Matrix I I ℂ).trace) : A = 1 := by
  rw [← sub_eq_zero,← trace_conjTranspose_mul_self_eq_zero_iff,conjTranspose_sub,
    conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,one_mul,u,mul_one,trace_sub,
    trace_sub,trace_sub,trace_conjTranspose,e,trace_one]
  simp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {S : OpenSubgroup (AbsGal ℚ)} {D : Hub} {n : ℕ} {τ : C.Tint D n}
theorem connected_print {χ : galMask K S → ℂ} (r : C.Reads S)
    (t : τ.Arch) (p : ∀ g : galMask K S, (τ.T (C.base.proj g)).trace = χ g) :
    ((∃ g, χ g ≠ χ 1) → ∃ l, C.paint l = 1 ∧ τ.T l ≠ 1) ∧
    (Linked χ → IsConnected (τ.T '' {l | C.paint l = 1})) := by
  let a := C.base.proj
  have m (g : galMask K S) : C.paint (a g) = 1 := (r.paint g).mpr g.property
  have one : (1 : Matrix (Fin n) (Fin n) ℂ).trace = χ 1 := by simpa [t.T_one] using p 1
  constructor
  · rintro ⟨g,d⟩
    exact ⟨_,m g,fun e => d ((p g).symm.trans ((congrArg trace e).trans one))⟩
  intro v
  let f := fun g : galMask K S => τ.T (a g)
  have eq : range f = τ.T '' {l | C.paint l = 1} := by
    ext M
    constructor
    · rintro ⟨g,rfl⟩; exact ⟨_,m g,rfl⟩
    rintro ⟨l,e,rfl⟩
    obtain ⟨g,rfl⟩ := r.paint_surj e
    exact ⟨g,rfl⟩
  rw [← eq]
  refine v.transfer (t.continuous.comp (a.continuous.comp continuous_subtype_val)) ?_
  intro g h e
  have z := matrix_test _ (t.unitary (m (g⁻¹*h))).1 ((p _).trans (e.trans one.symm))
  change τ.T (a g) = τ.T (a h)
  rw [← mul_one (τ.T (a g)),← z,← t.T_mul (m g),← map_mul]
  simp

end OAI.NumberTheory.Langlands.Reel
