module

public import OAI.NumberTheory.ShaAV.Descent.Complex
public import OAI.NumberTheory.ShaAV.Twist.Basic
public import OAI.NumberTheory.ShaAV.Statement.Restrict

/-!
# Inflation into the ambient field

Imitating the descent strategy of `ShaFiniteness.Descent`, inflate
a cocycle into the ambient framework, detect triviality, construct
the twisted action, and lift local solubility.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (A : AbVar k) (i : AlgebraicClosure K →ₐ[k] ℂ)

abbrev action := ambient A (base i)

def inflateZ : A.Z K →+ (fixer (ground i) → A.Point ℂ) where
  toFun z g := A.map i (z.val (cut i g))
  map_zero' := funext fun _ => map_zero (A.map i)
  map_add' _ _ := funext fun _ => map_add (A.map i) _ _

lemma inflateZ_apply (z) (g) : inflateZ A i z g = A.map i (z.val (cut i g)) := rfl

lemma map_act (g) (P) : A.map i (A.act (cut i g) P) = (action A i).act g (A.map i P) := by
  have h : i.comp (galHom k (cut i g)) = (gEquiv (base i) g).toAlgHom.comp i :=
    AlgHom.ext (cut_apply i g)
  rw [AbVar.act, ← A.map_comp, h, A.map_comp]
  rfl

lemma inflate_d (P) :
    inflateZ A i (A.d K P) = (action A i).boundary (A.map i P) := by
  funext g
  rw [inflateZ_apply, A.d_apply, map_sub, map_act]
  rfl


/-- Inflation into the ambient class group. -/
def inflate : A.H1 K →+ (action A i).Class :=
  QuotientAddGroup.map _ _ (inflateZ A i) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨_, (inflate_d A i P).symm⟩)

lemma inflate_mkClass (z) :
    inflate A i (A.mkClass K z) = (action A i).mkClass (inflateZ A i z) := rfl

omit [Algebra k ℂ] in
lemma z_one (z : A.Z K) : z.val 1 = 0 := by
  have h := z.property.2 1 1
  rw [mul_one, A.act_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma inflate_injective [NumberField K] : Function.Injective (inflate A i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [inflate_mkClass] at hx
  obtain ⟨Q, hQ⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨P, rfl⟩ := (ambient_descent A i Q).mp (by
    intro g
    let g' : fixer (ground i) := ⟨g.val, by
      rintro _ ⟨x, rfl⟩
      exact g.property _ ⟨_, rfl⟩⟩
    have h1 : cut i g' = 1 := by
      ext x
      exact i.injective ((cut_apply i g' x).trans (g.property _ ⟨x, rfl⟩))
    change (action A i).act g' Q = Q
    rw [← sub_eq_zero]
    refine (congrFun hQ g').trans ?_
    rw [inflateZ_apply, h1, z_one, map_zero])
  rw [← inflate_d] at hQ
  refine (A.mkClass_eq_zero z).mpr ⟨P, Subtype.ext ?_⟩
  funext σ
  obtain ⟨g, rfl⟩ := cut_surjective i σ
  exact A.map_injective i (congrFun hQ g)

/-- The twisted action. -/
def twisted (z : A.Z K) : Action (ground i) (A.Point ℂ) where
  act g P := inflateZ A i z g + (action A i).act g P
  act_one P := by rw [inflateZ_apply, map_one, z_one, map_zero, zero_add, Action.act_one]
  act_mul g h P := by
    rw [Action.act_mul, GAction.act_add, inflateZ_apply, map_mul, z.property.2, map_add,
      map_act, add_assoc]
    rfl

lemma twisted_add (z) (g) (P Q) :
    (twisted A i z).act g (P + Q) = (twisted A i z).act g P + (action A i).act g Q := by
  unfold twisted
  simp only [GAction.act_add, add_assoc]

lemma twisted_zero (z) (g) :
    (twisted A i z).act g 0 = inflateZ A i z g :=
  by unfold twisted; simp


open Filter Topology

lemma twisted_smooth [NumberField K] (z) : (twisted A i z).Smooth 0 := by
  have h : ∀ᶠ σ in 𝓝 1, z.val σ = z.val 1 :=
    (IsLocallyConstant.iff_eventually_eq _).mp z.property.1 1
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  haveI := NumberField.of_module_finite K E
  refine ⟨image (i.comp (E.val.restrictScalars k)), inferInstance, ?_⟩
  intro g hg
  have h0 : z.val (cut i g) = z.val 1 :=
    h ((E.mem_fixingSubgroup_iff _).mpr fun x hx =>
      i.injective ((cut_apply i g x).trans (hg _ ⟨⟨x, hx⟩, rfl⟩)))
  rw [twisted_zero, inflateZ_apply, h0, z_one, map_zero]

variable {L : Type} [Field L] [Algebra k L]

lemma inflateZ_res (j : AlgebraicClosure L →ₐ[k] ℂ)
    (f : Lift k K L) (h : j.comp f.top = i) (z)
    (g : fixer (ground i)) (hg : g.val ∈ fixer (ground j)) :
    inflateZ A j (A.resZ f z) ⟨g.val, hg⟩ = inflateZ A i z g := by
  rw [inflateZ_apply, A.resZ_apply, cut_compatible i j f h, ← A.map_comp, h]
  rfl


/-- If the class dies over a field, the twisted action has a point defined there. -/
lemma twisted_has_point (z : A.Z K) (f : Lift k K L)
    (b : L →ₐ[k] ℂ) (hb : b.comp f.base = base i)
    (hz : A.res f (A.mkClass K z) = 0) :
    ∃ Q, (twisted A i z).Defined (image b) Q := by
  obtain ⟨j, hj⟩ := extend_embedding b
  have ej : base j = b := AlgHom.ext hj
  subst b
  obtain ⟨f', hf', h⟩ := compatible i j _ hb
  rw [← A.res_eq f' f hf', A.res_mkClass, A.mkClass_eq_zero] at hz
  obtain ⟨P, hP⟩ := hz
  refine ⟨-(A.map j P), ?_⟩
  intro g hg
  have e : inflateZ A i z g = (action A i).act g (A.map j P) - A.map j P := by
    rw [← inflateZ_res A i j f' h z g hg, ← hP, inflate_d]
    rfl
  change inflateZ A i z g + (action A i).act g _ = _
  rw [e, GAction.act_neg]
  abel

end SAV.Descent
