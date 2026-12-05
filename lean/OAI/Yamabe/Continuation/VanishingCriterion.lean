module

public import OAI.Yamabe.Continuation.CohomologyEquivalence
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
public import OAI.Yamabe.Cohomology.DegreeZero

namespace OAI

open Yamabe.Cohomology.AlexanderSpanier

set_option autoImplicit false

public section
namespace Yamabe.Continuation.RationalCohomology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {n : ℤ}

/-- Explicit injectivity in homogeneous degree, with pullback notation. -/
theorem CohomologyEquiv.pull_injective {f : C(X,Y)} (h : CohomologyEquiv f) {a b : H Y}
    (ha : (cochainComplex Y).ClassHasDegree n a) (hb : (cochainComplex Y).ClassHasDegree n b)
    (he : H.pull f a = H.pull f b) : a = b :=
  (h.iso.inj n).eq ha hb he

theorem CohomologyEquiv.pull_surjective {f : C(X,Y)} (h : CohomologyEquiv f) {a : H X}
    (ha : (cochainComplex X).ClassHasDegree n a) : ∃ b : H Y, (cochainComplex Y).ClassHasDegree n b ∧ H.pull f b = a :=
  h.iso.surj n a ha

theorem cohomologyEquiv_of_pull (f : C(X,Y))
    (hi : ∀ n (a : H Y), (cochainComplex Y).ClassHasDegree n a → H.pull f a = 0 → a = 0)
    (hs : ∀ n (a : H X), (cochainComplex X).ClassHasDegree n a → ∃ b, H.pull f b = a) : CohomologyEquiv f :=
  (cohomologyEquiv_iff f).mpr fun n => ⟨hi n, RationalComplex.Hom.surjective_of_exists (hs n)⟩

theorem H_one_ne_zero [Nonempty X] : (1:H X) ≠ 0 := by
  intro h
  have : (1:ℚ) = 0 := H.smul_one_injective (X := X) (by simp [h])
  exact one_ne_zero this

private theorem cohomologyEquiv_out : Acyclic X ↔ CohomologyEquiv (ContinuousMap.const X ()) :=
    Iff.rfl

/-- Explicit acyclicity criterion. -/
theorem acyclic_iff : Acyclic X ↔ (1:H X) ≠ 0 ∧
    ∀ n (a : H X), (cochainComplex X).ClassHasDegree n a → ∃ c : ℚ, a = c • 1 := by
  rw [cohomologyEquiv_out]
  constructor
  · intro h
    refine ⟨fun h1 => H_one_ne_zero (X := Unit) ?_, ?_⟩
    · exact h.pull_injective H.on_one ((cochainComplex Unit).classHasDegree_zero _) (by simp [h1])
    · intro n a ha
      obtain ⟨b,_,rfl⟩ := h.pull_surjective ha
      exact ⟨_,H.pull_const () b⟩
  · rintro ⟨h1,hs⟩
    apply cohomologyEquiv_of_pull
    · intro n a _ h
      rw [H.pull_const] at h
      have hc : H.point a () = 0 := by
        by_contra hp
        apply h1
        simpa only [smul_zero, inv_smul_smul₀ hp] using congrArg ((H.point a ())⁻¹ • ·) h
      rw [H.eq_smul_point_of_subsingleton () a, hc, zero_smul]
    · intro n a ha
      obtain ⟨c,rfl⟩ := hs n a ha
      exact ⟨c • 1, by rw [map_smul, map_one]⟩

theorem Acyclic.one_ne (h : Acyclic X) : (1:H X) ≠ 0 := (acyclic_iff.mp h).1

theorem Acyclic.gen (h : Acyclic X) {a : H X}
    (ha : (cochainComplex X).ClassHasDegree n a) : ∃ c : ℚ, a = c • 1 :=
  (acyclic_iff.mp h).2 n _ ha

theorem Acyclic.zero (h : Acyclic X) (hn : n ≠ 0) : (cochainComplex X).Vanishes n := by
  intro a ha
  have h0 : (cochainComplex X).ClassHasDegree 0 a := by
    obtain ⟨c,rfl⟩ := h.gen ha
    exact H.on_one.smul _
  calc
    a = (cochainComplex X).π n ((cochainComplex X).π 0 a) := by rw [h0.eq, ha.eq]
    _ = 0 := by rw [RationalComplex.ππ, ite_eq_right hn]

theorem Acyclic.nonempty (h : Acyclic X) : Nonempty X := by
  by_contra hx
  have hall : (1 : cochainComplex X) = 0 := GermEq.ext fun x => (hx ⟨x⟩).elim
  exact h.one_ne (by rw [← cochainComplex.cl_one, hall, map_zero])

theorem Acyclic.even (h : Acyclic X) : OddVanishes X := fun _ hn => h.zero (by rcases hn with ⟨k,hk⟩; omega)

/-- For connected spaces, only check positive degrees. -/
theorem acyclic_iff_pos [ConnectedSpace X] :
    Acyclic X ↔ ∀ n : ℤ, 0 < n → (cochainComplex X).Vanishes n := by
  refine ⟨fun h _ hn => h.zero hn.ne', fun hp =>
    acyclic_iff.mpr ⟨H_one_ne_zero, ?_⟩⟩
  intro n a ha
  rcases lt_trichotomy n 0 with hn|hn|hn
  · exact ⟨0, by rw [H.Z_negative n hn a ha, zero_smul]⟩
  · subst n
    let x := Classical.arbitrary X
    exact ⟨_, ha.eq.symm.trans (H.π_zero_connected x a)⟩
  · exact ⟨0, by rw [hp n hn a ha, zero_smul]⟩

end Yamabe.Continuation.RationalCohomology
end

end OAI
