module
public import OAI.NumberTheory.ShaAV.PV.Morphisms
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Noetherian property and consequences -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open TopologicalSpace

attribute [local instance] top

variable (X : PV)

theorem noetherian : NoetherianSpace X := by
  let I (U : Opens X) : Ideal (MvPolynomial X.ι ℂ) :=
    ⨅ x ∉ U, RingHom.ker (MvPolynomial.eval (X.coord x))
  have mem {U : Opens X} {p} : p ∈ I U ↔ ∀ x ∉ U, X.ev p x = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker, ev_apply]
  have le (U V : Opens X) : I U ≤ I V ↔ U ≤ V := by
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨d,f,hf,hnz,hsub⟩ := X.mem_nhds.mp (U.isOpen.mem_nhds hx)
      obtain ⟨p,-,rfl⟩ := X.mem_forms.mp hf
      exact hnz (mem.mp (h (mem.mpr (fun _ hy => not_not.mp fun nz => hy (hsub nz)))) _ hn)
    · intro h p hp
      exact mem.mpr fun _ hx => mem.mp hp _ (mt (@h _) hx)
  exact StrictMono.wellFoundedGT (f := I) (by
    intro U V h
    rwa [lt_iff_le_not_ge, le, le, ← lt_iff_le_not_ge])

theorem t1Space : T1Space X :=
  ⟨fun x => (Reg.id X).isClosed_eq (Reg.const X X x)⟩

variable {X} {Y : PV} {φ : X → Y}

theorem Presents.isOpen_support {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g) :
    X.IsOpen (Function.support g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine X.mem_nhds.mpr ⟨_,_, h (Y.lead (φ x)), ?_, ?_⟩
  · simpa [var] using hx
  · exact fun _ hy => (mul_ne_zero_iff.mp hy).1

/-- All presentations needed to define the map can be taken in a single positive degree. -/
theorem Reg.uniform (h : X.Reg Y φ) :
    ∃ d > 0, ∀ x, ∃ g, g x ≠ 0 ∧ X.Presents Y φ d g := by
  haveI := X.noetherian
  let U (d : ℕ) := {x | ∃ g, g x ≠ 0 ∧ X.Presents Y φ d g}
  have ho (d : ℕ) : X.IsOpen (U d) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g,hx,hg⟩
    exact Filter.mem_of_superset (hg.isOpen_support.mem_nhds hx) fun _ hy => ⟨g,hy,hg⟩

  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    rintro d x ⟨g,hx,hg⟩
    refine ⟨g * X.var (X.lead x), by simpa [var] using hx, fun j => ?_⟩
    rw [mul_right_comm]
    exact X.mul_mem (hg j) (X.var_mem _)
  obtain ⟨d,hd⟩ := isCompact_univ.elim_directed_cover U ho
    (fun x _ => Set.mem_iUnion.mpr (h.presents x)) mono.directed_le
  exact ⟨d+1,d.succ_pos,fun x => mono (Nat.le_succ _) (hd (Set.mem_univ x))⟩

end SAV.PV
