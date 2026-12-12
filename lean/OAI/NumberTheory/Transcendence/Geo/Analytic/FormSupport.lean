module
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart

/-!
# Support of a form
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Form
open Set Filter Topology
open TopologicalSpace (Opens)
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Plots X] {U : Opens X} {K K' : Set X}
  {α β : Form X U}

/-- The form vanishes outside K. -/
@[expose] def SupportedIn (α : Form X U) (K : Set X) : Prop :=
  ∀ x ∉ K, α.ZeroAt x

theorem supportedIn_zero : (0 : Form X U).SupportedIn K :=
  fun _ _ => eqAt_zero

namespace SupportedIn

theorem mono (h : α.SupportedIn K) (sub : K ⊆ K') : α.SupportedIn K' :=
  fun x hx => h x (fun h => hx (sub h))

theorem inter (h : α.SupportedIn K) (h' : α.SupportedIn K') :
    α.SupportedIn (K ∩ K') := by
  intro x hx
  by_cases hx₁ : x ∈ K
  · exact h' x (fun hx₂ => hx ⟨hx₁,hx₂⟩)
  · exact h x hx₁

protected theorem add (h : α.SupportedIn K) (h' : β.SupportedIn K) :
    (α + β).SupportedIn K :=
  fun x hx => by simpa only [zero_add] using (h x hx).add (h' x hx)

protected theorem smul (h : α.SupportedIn K) (c : ℂ) :
    (c • α).SupportedIn K :=
  fun x hx => by simpa only [smul_zero] using (h x hx).smul c

protected theorem neg (h : α.SupportedIn K) : (-α).SupportedIn K :=
  fun x hx => by simpa only [neg_zero] using (h x hx).neg

theorem mul_right (h : α.SupportedIn K) (β : Form X U) :
    (α * β).SupportedIn K :=
  fun x hx => by simpa only [zero_mul] using (h x hx).mul (.refl β x)

theorem mul_left (h : α.SupportedIn K) (β : Form X U) :
    (β * α).SupportedIn K :=
  fun x hx => by simpa only [mul_zero] using (EqAt.refl β x).mul (h x hx)

protected theorem bar (h : α.SupportedIn K) : (bar α).SupportedIn K :=
  fun x hx => by simpa only [map_zero] using (h x hx).bar

protected theorem proj (h : α.SupportedIn K) (n : ℤ) : (proj n α).SupportedIn K :=
  fun x hx => by simpa only [map_zero] using (h x hx).proj n

protected theorem d (h : α.SupportedIn K) (hc : IsClosed K) : (d α).SupportedIn K := by
  intro x hx
  by_cases hu : x ∈ U
  · simpa only [map_zero] using eqAt_d ((hc.isOpen_compl.eventually_mem hx).mono h) hu hu
  · exact zeroAt_of_notMem hu

theorem exists_extend (h : α.SupportedIn K) (hc : IsClosed K) (sub : K ⊆ U) :
    ∃ β : Form X, β.SupportedIn K ∧ ∀ x, β.EqAt α x := by
  refine (exists_of_local (U := ⊤) (fun x β => β.EqAt α x)
    (by intro _ _ _ _ _ _ _ _ he; exact ⟨(·.trans he.symm), (·.trans he)⟩) ?_).imp ?done
  case done =>
    exact fun _ he => ⟨fun x hx => ((he x trivial).trans (h x hx)).trans eqAt_zero,
      fun x => he x trivial⟩
  intro x _
  by_cases hx : x ∈ K
  · exact ⟨U, sub hx, α, fun _ _ _ => .refl _ _⟩
  · exact ⟨⟨_, hc.isOpen_compl⟩, hx, 0, fun y hy _ => eqAt_zero.trans (h y hy).symm⟩

end SupportedIn

@[expose] def supported (U : Opens X) (K : Set X) : Submodule ℂ (Form X U) where
  carrier := {α | α.SupportedIn K}
  zero_mem' := supportedIn_zero
  add_mem' := SupportedIn.add
  smul_mem' := fun c _ h => SupportedIn.smul h c

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Plots E] [IsSmoothModel E] {k : Reg}

theorem SupportedIn.chart (h : α.SupportedIn K) (e : RegChart k X E)
    (y : E) (hy : y ∈ e.target) (hn : y ∉ e '' K) :
    α.eval e.symm y = 0 :=
  (h _ (fun hx => hn ⟨_, hx, e.right_inv hy⟩)).eval_eq_zero

theorem exists_supportedIn_chart (e : RegChart k X E) (hc : IsClosed K) (sub : K ⊆ e.source)
    (a : E → Ext E) (ha : SmoothOn a e.target) (hz : ∀ y ∈ e.target, y ∉ e '' K → a y = 0) :
    ∃ α : Form X, α.SupportedIn K ∧ ∀ y ∈ e.target, α.eval e.symm y = a y := by
  let α : Form X e.openSource :=
    ofSingle e subset_rfl a (ha.mono inter_subset_left)
  have eq (y) (hy : y ∈ e.target) : α.eval e.symm y = a y :=
    eval_ofSingle e ⟨hy, e.map_target hy⟩
  have hs : α.SupportedIn K := by
    intro x hx
    by_cases hx' : x ∈ e.source
    · rw [zeroAt_chart e hx', eq _ (e.map_source hx')]
      refine hz _ (e.map_source hx') ?_
      rintro ⟨z, hz, he⟩
      have : z = x := by rw [← e.left_inv (sub hz), he, e.left_inv hx']
      exact hx (this ▸ hz)
    · exact zeroAt_of_notMem hx'
  obtain ⟨β, hβ, h⟩ := hs.exists_extend hc sub
  exact ⟨β, hβ, fun _ hy => (h _).eval.trans (eq _ hy)⟩

end OAI.NumberTheory.Transcendence.Analytic.Form
