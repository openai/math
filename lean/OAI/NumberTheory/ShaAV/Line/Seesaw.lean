module
public import OAI.NumberTheory.ShaAV.Line.FiberTests
public import OAI.NumberTheory.ShaAV.Line.Unique

/-!
# Seesaw and closed loci

On an irreducible fiber, a line is trivial if and only if it and its inverse
have nonzero sections; thus the trivial locus is closed by `isOpen_detects`
with no test points. For a fiberwise-trivial line, a choice of trivialization
along one axis gives a simultaneous trivialization by `regular_of_detects`
with a single test point.
-/

public section

namespace SAV.PV.Line

variable {X Y : PV}

/-- Existence of a nonzero section. -/
@[expose] def Effective (L : X.Line) : Prop :=
  ∃ f ∈ L.Γ, f ≠ 0

theorem effective_iff (L : X.Line) : L.Effective ↔ ¬Detects ∅ L.Γ := by
  simp [Effective, Detects]

theorem effective_of_trivial {L : X.Line} (h : X.cls L = 1) (x : X) : L.Effective := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  exact ⟨u, hu.mem, fun he => hu.ne x (congrFun he x)⟩

theorem trivial_iff (L : X.Line) (hX : X.Irred) :
    X.cls L = 1 ↔ L.Effective ∧ (L⁻¹).Effective := by
  constructor
  · intro h
    letI := X.top
    haveI : IrreducibleSpace X := hX
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨effective_of_trivial h x, effective_of_trivial (by rw [map_inv, h, inv_one]) x⟩
  · rintro ⟨⟨f, hf, hf'⟩, ⟨g, hg, hg'⟩⟩
    exact (unit_of_inverse hf hg hf' hg' hX).cls_eq_one

theorem isClosed_effective (L : (X.prod Y).Line) :
    Y.IsClosed {y | (row X Y y L).Effective} := by
  letI := Y.top
  simp_rw [effective_iff]
  exact (L.isOpen_detects ∅).isClosed_compl

theorem isClosed_trivial (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (row X Y y L) = 1} := by
  letI := Y.top
  simp_rw [fun N => trivial_iff N hX, ← map_inv]
  exact L.isClosed_effective.inter (L⁻¹).isClosed_effective

theorem detects_singleton {L : X.Line} (h : X.cls L = 1) (hX : X.Irred) (x : X) :
    Detects {x} L.Γ := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  intro f hf hvan
  have hsum : f + u = u :=
    eq_of_eval (L.Γ.add_mem hf hu.mem) hu hX (x := x)
      (by rw [Pi.add_apply, hvan x rfl, zero_add])
  exact add_right_cancel (hsum.trans (zero_add u).symm)

/-- Seesaw from interpolation at one point in each fiber. -/
theorem trivial_of_rows (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
    (h : ∀ y, X.cls (row X Y y L) = 1)
    (h₀ : Y.cls (col X Y x₀ L) = 1) :
    (X.prod Y).cls L = 1 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h₀
  have he (y : Y) : ∃ v, (row X Y y L).Unit v ∧ v x₀ = u y := by
    obtain ⟨v, hv, hv₀⟩ := exists_unit (h y) x₀
    exact ⟨_, hv.smul (hu.ne y), by simp [hv₀]⟩
  choose v hv hv₀ using he
  let s (p : X.prod Y) := v p.2 p.1
  have hs₀ : (fun y => s (x₀, y)) = u := funext hv₀
  refine cls_eq_one_iff.mpr ⟨s, ?_, fun p => (hv p.2).ne p.1⟩
  rintro ⟨x, y⟩
  refine regular_of_detects (detects_singleton (h y) hX x₀) s (fun y => (hv y).mem) ?_ x
  rintro _ rfl
  rw [hs₀]
  exact hu.regAt y

end SAV.PV.Line
