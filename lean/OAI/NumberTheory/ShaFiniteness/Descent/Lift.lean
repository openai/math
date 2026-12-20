module

public import OAI.NumberTheory.ShaFiniteness.Descent.Eval
public import OAI.NumberTheory.ShaFiniteness.Descent.Class

/-!
# Embedding H¹
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Descent.Frame
open scoped Classical
open OAI.NumberTheory.RankCircuits EC XL OAI.NumberTheory.ShaFiniteness.Galois

variable {W : WeierstrassCurve ℚ} {E : Geo}
  (F : Frame W E.toModel)

section
variable {Ω Ω' : Type} [Field Ω] [CharZero Ω] [Field Ω'] [CharZero Ω']

def inclPt (j : Ω →+* ℂ) : PointsOf W Ω →+ Pt :=
  F.equiv.toAddMonoidHom.comp (Reef.Pt.act j)

lemma inclPt_injective (j : Ω →+* ℂ) : Function.Injective (F.inclPt j) :=
  F.equiv.injective.comp (Reef.Pt.act_injective j)

lemma inclPt_act (j : Ω →+* ℂ) (i : Ω' →+* Ω) (j' : Ω' →+* ℂ)
    (h : ∀ x, j (i x) = j' x) (P) :
    F.inclPt j (Reef.Pt.act i P) = F.inclPt j' P := by
  obtain rfl : j' = j.comp i := (RingHom.ext h).symm
  exact congrArg F.equiv (Reef.Pt.act_act ..)


lemma inclPt_cov (j : Ω →+* ℂ) (i : Ω →+* Ω) (g : AutC)
    (h : ∀ x, j (i x) = g (j x)) (P) :
    F.inclPt j (Reef.Pt.act i P) = E.auto g (F.inclPt j P) := by
  rw [inclPt_act _ _ _ (g.toRingHom.comp j) h]
  exact (congrArg F.equiv (Reef.Pt.act_act ..)).symm.trans (F.equiv_act ..)

lemma exists_inclPt (j : Ω →ₐ[ℚ] ℂ) (P : Pt) (h : P ∈ Defined E j.fieldRange) :
    ∃ Q, F.inclPt j.toRingHom Q = P := by
  obtain ⟨Q,rfl⟩ := F.equiv.surjective P
  have hh (g : AutC) (hg : Fixes g j.fieldRange) : Reef.Pt.act g.toRingHom Q = Q :=
    F.equiv.injective ((F.equiv_act ..).trans (h g hg))
  have hx : Q.x ∈ j.fieldRange := mem_iff_fixed.mpr fun g hg => by
    change g.toRingHom Q.x = _
    rw [← Reef.Pt.x_act, hh g hg]
  have hy : Q.y ∈ j.fieldRange := mem_iff_fixed.mpr fun g hg => by
    change g.toRingHom Q.y = _
    rw [← Reef.Pt.y_act, hh g hg]
  obtain ⟨R,hR⟩ := Reef.Pt.exists_act j.toRingHom (Q := Q) hx hy
  exact ⟨R,congrArg F.equiv hR⟩

end


variable (j : Qbar →ₐ[ℚ] ℂ)

def restrict : AutC →* Gal(Qbar/ℚ) :=
  (resG ℚ j).comp
    { toFun := fun g => { g with commutes' := fun x => by simp }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

lemma restrict_spec (g : AutC) (x) : j (restrict j g x) = g (j x) :=
  resG_spec ℚ j { g with commutes' := fun x => by simp } x

lemma restrict_surjective : Function.Surjective (restrict j) := by
  intro σ
  have := countable_alg Qbar
  obtain ⟨g,hg⟩ := extend_pair j.toRingHom (j.comp σ.toAlgHom).toRingHom
  exact ⟨g,DFunLike.ext _ _ fun x => j.injective ((restrict_spec j g x).trans (hg x))⟩

lemma restrict_eq_one (g : AutC) (hg : Fixes g j.fieldRange) : restrict j g = 1 :=
  DFunLike.ext _ _ fun x => j.injective ((restrict_spec j g x).trans (hg _ ⟨x,rfl⟩))

def liftZ : cocycles W ℚ Qbar →+ (AutC → Pt) :=
  AddMonoidHom.pi fun g => (F.inclPt j.toRingHom).comp (evalZ (restrict j g))

lemma liftZ_apply (a) (g) : F.liftZ j a g = F.inclPt j.toRingHom (evalZ (restrict j g) a) := rfl

lemma liftZ_mul (a) (g h) :
    F.liftZ j a (g * h) = F.liftZ j a g + E.auto g (F.liftZ j a h) := by
  rw [liftZ_apply, liftZ_apply, liftZ_apply, map_mul, evalZ_mul, map_add,
    inclPt_cov _ _ _ g (restrict_spec j g)]


lemma liftZ_alg (a) (g) : F.liftZ j a g ∈ Algebraic E := by
  intro f hf
  have h (x) : j.toRingHom (RingHom.id Qbar x) = f (j.toRingHom x) :=
    (hf _ (mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom j
      (Algebra.IsAlgebraic.isAlgebraic x)))).symm
  rw [liftZ_apply, ← F.inclPt_cov _ _ _ h, Reef.Pt.act_id]

lemma liftZ_smooth (a) :
    ∃ K : Amb, NumberField K ∧ ∀ g, Fixes g K → F.liftZ j a g = 0 := by
  obtain ⟨L,hfin,h⟩ := (krullTopology_mem_nhds_one_iff ..).1 ((evalZ_cont a).eventually_eq 1)
  have := (L.equivMap j).toLinearEquiv.finiteDimensional
  refine ⟨L.map j, NumberField.of_module_finite ℚ _, fun g hg => ?_⟩
  have h' : evalZ (restrict j g) a = evalZ 1 a :=
    h ((L.mem_fixingSubgroup_iff _).2 fun x hx => j.injective
      ((restrict_spec j g x).trans (hg _ ⟨x,hx,rfl⟩)))
  rw [liftZ_apply, h', evalZ_one, map_zero]

lemma liftZ_coboundary (P : PointsOf W Qbar) :
    F.liftZ j (coboundary W ℚ Qbar P) = Twist.boundary E (F.inclPt j.toRingHom P) := by
  funext g
  rw [liftZ_apply, evalZ_coboundary, map_sub,
    inclPt_cov _ _ _ g (restrict_spec j g), Twist.boundary_apply]


/-- Embedding from continuous Galois cohomology. -/
def liftH : H1 W ℚ Qbar →+ Twist.Class E :=
  QuotientAddGroup.map _ _ (F.liftZ j) (by
    rintro _ ⟨P,rfl⟩
    exact ⟨_,(F.liftZ_coboundary j P).symm⟩)

lemma liftH_mkH (a) : F.liftH j (mkH a) = Twist.mkClass E (F.liftZ j a) := rfl

lemma liftH_injective : Function.Injective (F.liftH j) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  obtain ⟨a,rfl⟩ := mkH_surjective x
  rw [liftH_mkH, Twist.mkClass_eq_zero] at h
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,rfl⟩ := F.exists_inclPt j P (by
    intro g hg
    rw [← sub_eq_zero, ← Twist.boundary_apply, hP, liftZ_apply,
      restrict_eq_one j g hg, evalZ_one, map_zero])
  refine (mkH_eq_zero a).mpr ⟨Q, fun σ => ?_⟩
  obtain ⟨g,rfl⟩ := restrict_surjective j σ
  apply F.inclPt_injective j.toRingHom
  rw [← liftZ_apply, map_sub, inclPt_cov _ _ _ g (restrict_spec j g),
    ← Twist.boundary_apply, hP]

end OAI.NumberTheory.ShaFiniteness.Descent.Frame
