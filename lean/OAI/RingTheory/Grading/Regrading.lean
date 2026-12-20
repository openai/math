module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import OAI.RingTheory.Grading.Coaction

/-!
# Regrading

`G.regrade φ` is pushforward along an additive monoid homomorphism `φ`.
The projection at `e` sums projections over the preimage;
the support maps onto the regraded support.
-/

public noncomputable section

namespace OAI.RingTheory.Grading

open AddMonoidAlgebra

variable {Γ Δ Ω A B : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Δ] [AddCommMonoid Ω]
  [CommRing A] [CommRing B]
  (G : Grading Γ A) (φ : Γ →+ Δ) {d : Γ} {e : Δ} {x : A}

/-- Pushforward of gradings. -/
def regrade : Grading Δ A where
  coaction := (mapDomainRingHom A φ).comp G.coaction
  homogeneous_induction _ hom add x := by
    refine G.induction x ?_ add
    intro d x hx
    apply hom (φ d)
    change mapDomain φ (G.coaction x) = _
    rw [hx.coaction, mapDomain_single]

theorem coaction_regrade (x : A) :
    (G.regrade φ).coaction x = mapDomain φ (G.coaction x) := by rfl

variable {G} in
theorem HasDegree.regrade (hx : G.HasDegree d x) :
    (G.regrade φ).HasDegree (φ d) x :=
  ⟨by rw [coaction_regrade, hx.coaction, mapDomain_single]⟩

variable {G} in
theorem IsHomogeneous.regrade (hx : G.IsHomogeneous x) : (G.regrade φ).IsHomogeneous x := by
  obtain ⟨_, hx⟩ := hx
  exact (hx.regrade φ).isHomogeneous

instance {R : Type*} [CommRing R] [Algebra R A] [G.DegreeZeroScalars R] :
    (G.regrade φ).DegreeZeroScalars R where
  hasDegree c := by simpa only [map_zero] using (G.hasDegree_algebraMap c).regrade φ

theorem proj_regrade [DecidableEq Δ] (e : Δ) (x : A) :
    (G.regrade φ).proj e x = ∑ d ∈ G.degreeSupport x with φ d = e, G.proj d x := by
  rw [Finset.sum_filter]
  conv_lhs => rw [← G.sum_proj x, map_sum]
  exact Finset.sum_congr rfl fun d _ => ((G.hasDegree_proj d x).regrade φ).proj

theorem proj_proj_regrade [DecidableEq Δ] (d : Γ) (e : Δ) (x : A) :
    G.proj d ((G.regrade φ).proj e x) = if φ d = e then G.proj d x else 0 := by
  induction x using G.induction with
  | deg i x hx =>
    rw [(hx.regrade φ).proj]
    obtain rfl | h := eq_or_ne i d
    · split <;> simp_all
    · rw [hx.proj_eq_zero h, ite_self]
      split
      · exact hx.proj_eq_zero h
      · exact map_zero _
  | add _ _ hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    split
    · rfl
    · rw [add_zero]

theorem hasDegree_regrade_iff :
    (G.regrade φ).HasDegree e x ↔ ∀ d ∈ G.degreeSupport x, φ d = e := by
  classical
  rw [← proj_eq_self]
  constructor
  · intro he d hd
    by_contra hn
    exact G.mem_degreeSupport.mp hd (by rw [← he, proj_proj_regrade, ite_eq_right hn])
  · intro h
    rw [proj_regrade, Finset.filter_true_of_mem h, sum_proj]

theorem mem_degreeSupport_regrade :
    e ∈ (G.regrade φ).degreeSupport x ↔ ∃ d ∈ G.degreeSupport x, φ d = e := by
  classical
  rw [mem_degreeSupport]
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [proj_regrade, Finset.sum_filter]
    exact Finset.sum_eq_zero fun d hd => ite_eq_right (hn d hd)
  · rintro ⟨d, hd, rfl⟩ h0
    have h := G.proj_proj_regrade φ d (φ d) x
    rw [ite_eq_left rfl, h0, map_zero] at h
    exact G.mem_degreeSupport.mp hd h.symm

theorem degreeSupport_regrade [DecidableEq Δ] (x : A) :
    (G.regrade φ).degreeSupport x = (G.degreeSupport x).image φ := by
  ext
  rw [mem_degreeSupport_regrade, Finset.mem_image]

theorem respects_regrade_iff (H : Grading Δ B)
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) :
    (G.regrade φ).Respects H f ↔ ∀ d x, G.HasDegree d x → H.HasDegree (φ d) (f x) := by
  refine ⟨fun h _ _ hx => h (hx.regrade φ), ?_⟩
  intro h e x hx
  rw [← G.sum_proj x, map_sum]
  refine H.hasDegree_sum fun d hd => ?_
  rw [← (G.hasDegree_regrade_iff φ).mp hx d hd]
  exact h d _ (G.hasDegree_proj ..)

theorem regrade_eq (H : Grading Δ A)
    (h : ∀ d x, G.HasDegree d x → H.HasDegree (φ d) x) : G.regrade φ = H :=
  (G.regrade φ).ext H fun _ _ hx =>
    (G.respects_regrade_iff φ H (AddMonoidHom.id A)).mpr h hx

@[simp] theorem regrade_id : G.regrade (.id Γ) = G :=
  G.regrade_eq _ _ fun _ _ hx => hx

theorem regrade_comp (ψ : Δ →+ Ω) :
    G.regrade (ψ.comp φ) = (G.regrade φ).regrade ψ :=
  G.regrade_eq _ _ fun _ _ hx => (hx.regrade φ).regrade ψ

variable {G} in
theorem Respects.regrade {H : Grading Γ B}
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}
    (hf : G.Respects H f) :
    (G.regrade φ).Respects (H.regrade φ) f :=
  (G.respects_regrade_iff ..).mpr fun _ _ hx => (hf hx).regrade φ

section
variable {φ} (hinj : Function.Injective φ)
include hinj

theorem proj_regrade_of_injective (d : Γ) (x : A) :
    (G.regrade φ).proj (φ d) x = G.proj d x := by
  rw [← coeff_coaction, coaction_regrade, ← G.coeff_coaction]
  exact Finsupp.mapDomain_apply_of_injective hinj _ _

theorem hasDegree_regrade_of_injective :
    (G.regrade φ).HasDegree (φ d) x ↔ G.HasDegree d x := by
  rw [← proj_eq_self, proj_regrade_of_injective _ hinj, proj_eq_self]

theorem isHomogeneous_regrade_of_injective :
    (G.regrade φ).IsHomogeneous x ↔ G.IsHomogeneous x := by
  refine ⟨?_, IsHomogeneous.regrade φ⟩
  rintro ⟨e, hx⟩
  obtain rfl | h := eq_or_ne x 0
  · exact G.isHomogeneous_zero
  obtain ⟨d, hd⟩ := G.degreeSupport_nonempty.mpr h
  obtain rfl := (G.hasDegree_regrade_iff φ).mp hx d hd
  exact ((G.hasDegree_regrade_of_injective hinj).mp hx).isHomogeneous

end

end OAI.RingTheory.Grading
