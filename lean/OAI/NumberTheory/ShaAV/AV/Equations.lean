module

public import OAI.NumberTheory.ShaAV.AV.Poly
public import OAI.NumberTheory.ShaAV.PV.Homogeneous
public import OAI.NumberTheory.ShaFiniteness.Green.Number
import OAI.NumberTheory.ShaAV.AV.Pivot

/-!
# Finite equations and fields of definition

We fix finite homogeneous generators of the ideal which are defined over
any field of definition of the variety.
-/

@[expose] public section
noncomputable section
namespace SAV.PV
open MvPolynomial hiding X
open Module OAI.NumberTheory.ShaFiniteness

variable {X : PV} {g : AutC}

theorem Stable.map_mem_equationsAt (hg : X.Stable g)
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hp : P ∈ X.equationsAt d) :
    P.map g.toRingHom ∈ X.equationsAt d := by
  obtain ⟨h1,h2⟩ := mem_equationsAt.mp hp
  exact mem_equationsAt.mpr ⟨h1.map _, by rw [← hg.gal_ev, h2, map_zero]⟩

variable (X)

theorem exists_equations_basis (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (X.equationsAt d))) ℂ (X.equationsAt d),
      ∀ g, X.Stable g → ∀ j, (b j).val.map g.toRingHom = (b j).val := by
  obtain ⟨b,hb⟩ := exists_fixed_basis (fun i => (lcoeff ℂ i).comp (X.equationsAt d).subtype)
    (fun P h => Subtype.ext (MvPolynomial.ext _ _ fun i => (h i)))
  refine ⟨b, fun g hg j => MvPolynomial.ext _ _ fun i => (coeff_map ..).trans (hb g ?_ j i)⟩
  exact fun P => ⟨⟨_, hg.map_mem_equationsAt P.prop⟩, fun i => coeff_map g.toRingHom _ _⟩

private theorem finite_equations :
    ∃ s : Finset (MvPolynomial X.ι ℂ), Ideal.span (s : Set _) = X.I ∧
      ∀ P ∈ s, (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P := by
  let S := {P | P ∈ X.I ∧ (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P}
  have le (d : ℕ) (Q : X.equationsAt d) : Q.val ∈ Ideal.span S := by
    obtain ⟨b,hb⟩ := X.exists_equations_basis d
    let U := Submodule.comap (X.equationsAt d).subtype ((Ideal.span S).restrictScalars ℂ)
    have h : ⊤ ≤ U := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      obtain ⟨h1,h2⟩ := mem_equationsAt.mp (b j).prop
      exact Ideal.subset_span (s := S) ⟨(mem_I_homogeneous h1).mpr h2, ⟨d,h1⟩, fun g hg => hb g hg j⟩
    exact h (Submodule.mem_top (x := Q))
  have h : Ideal.span S = X.I := by
    refine le_antisymm (Ideal.span_le.mpr fun _ h => h.1) ?_
    intro P hp
    rw [← sum_homogeneousComponent P]
    exact sum_mem fun d _ => le d ⟨_, mem_equationsAt.mpr
      ⟨homogeneousComponent_isHomogeneous d P,
        ev_eq_zero_of_mem_I (homogeneousComponent_mem_I hp d)⟩⟩
  have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  exact ⟨s, he.symm.trans h, fun _ hp => (hs hp).2⟩

/-- Finite homogeneous generators compatible with fields of definition. -/
@[no_expose] def equations : Finset (MvPolynomial X.ι ℂ) :=
  (finite_equations X).choose

theorem span_equations : Ideal.span (X.equations : Set _) = X.I :=
  (finite_equations X).choose_spec.1

variable {X} {P : MvPolynomial X.ι ℂ}

theorem equations_mem (hp : P ∈ X.equations) : P ∈ X.I := by
  rw [← X.span_equations]
  exact Ideal.subset_span hp

theorem equations_homogeneous (hp : P ∈ X.equations) : ∃ d, P.IsHomogeneous d :=
  ((finite_equations X).choose_spec.2 P hp).1

theorem Stable.map_equations (hg : X.Stable g) (hp : P ∈ X.equations) :
    P.map g.toRingHom = P :=
  ((finite_equations X).choose_spec.2 P hp).2 _ hg

theorem equations_eval (hp : P ∈ X.equations) (x : X) : P.eval (X.coord x) = 0 := by
  simpa using mem_I_cone.mp (equations_mem hp) x 1

theorem cut_equations {u : X.ι → ℂ} (hu : Normalized u)
    (hv : ∀ P ∈ X.equations, P.eval u = 0) : ∃ x, X.coord x = u := by
  have h : X.I ≤ RingHom.ker (eval u) := by
    rw [← X.span_equations]
    exact Ideal.span_le.mpr fun P hp => hv P hp
  refine X.cut hu fun d P hp he => ?_
  have he' : X.ev P = 0 := by
    funext x
    change aeval (X.coord x) _ = 0
    rw [aeval_eq_eval, he]
  exact h ((mem_I_homogeneous hp).mpr he')

variable {F : Amb}

theorem Defined.coeff_equations (h : X.Defined F) (hp : P ∈ X.equations) (m : X.ι →₀ ℕ) :
    P.coeff m ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← coeff_map, (h hg).map_equations hp]

theorem defined_of_equations (h : ∀ P ∈ X.equations, ∀ m, P.coeff m ∈ F) : X.Defined F := by
  refine defined_of_exists fun g hg x => cut_equations ((X.normalized x).act g) fun P hp => ?_
  have e : P.map g.toRingHom = P :=
    MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hg _ (h P hp m))
  exact calc
    P.eval (g ∘ X.coord x) = g (P.eval (X.coord x)) := by
      have := map_eval g.toRingHom (X.coord x) P
      rw [e] at this
      exact this.symm
    _ = 0 := by rw [equations_eval hp, map_zero]

theorem defined_of_dense (h : X.Dense {x | X.Rat F x}) : X.Defined F := by
  apply defined_of_exists
  intro g hg x
  apply X.cut ((X.normalized x).act g)
  intro d P hp he
  let Q := P.map g.symm.toRingHom
  have map (v : X.ι → ℂ) : Q.eval v = g.symm (P.eval (g ∘ v)) := by
    have := map_eval g.symm.toRingHom (g ∘ v) P
    rw [show g.symm.toRingHom ∘ (g ∘ v) = v from funext fun i => g.symm_apply_apply _] at this
    exact this.symm
  have hQ : X.ev Q ∈ X.forms d := ⟨_, hp.map _, rfl⟩
  letI := X.top
  have ho : _root_.IsOpen (Function.support (X.ev Q)) :=
    TopologicalSpace.GenerateOpen.basic _ ⟨_, _, hQ, rfl⟩
  by_contra hn
  have hx : x ∈ Function.support (X.ev Q) := by
    change aeval _ Q ≠ 0
    rw [aeval_eq_eval, map, map_ne_zero]
    exact hn
  obtain ⟨y,hy,hyr⟩ := h.inter_open_nonempty _ ho ⟨_,hx⟩
  apply hy
  change aeval _ Q = 0
  rw [aeval_eq_eval, map, show g ∘ X.coord y = X.coord y from
    funext fun i => hg _ (hyr i), he, map_zero]

private def finiteCoefficients (X : PV) : Set ℂ :=
  ⋃ P ∈ X.equations, Set.range (fun m => P.coeff m)

private theorem finite_coefficients (X : PV) : (finiteCoefficients X).Finite := by
  classical
  refine X.equations.finite_toSet.biUnion (fun P _ => ?_)
  apply ((P.support.finite_toSet.image (fun m => P.coeff m)).insert 0).subset
  rintro _ ⟨m,rfl⟩
  by_cases hm : P.coeff m = 0
  · exact Or.inl hm
  · exact Or.inr ⟨m, mem_support_iff.mpr hm, rfl⟩

theorem Defined.exists_numberField (h : X.Defined alg) :
    ∃ F : Amb, NumberField F ∧ X.Defined F := by
  have ha : ∀ x ∈ finiteCoefficients X, x ∈ alg := by
    intro x hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨m,rfl⟩ := hx
    exact h.coeff_equations hP m
  exact ⟨_, numberField_adjoin (finite_coefficients X) ha,
    defined_of_equations fun P hp m => IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion₂.mpr ⟨P,hp,m,rfl⟩)⟩

end SAV.PV
