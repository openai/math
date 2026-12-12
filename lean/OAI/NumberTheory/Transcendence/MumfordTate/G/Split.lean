module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.SplitDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Splitting
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-! # Split components in theorem G -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate
open scoped Pointwise

public theorem splitTheorem : SplitTheorem := by
  rintro K _ n _ _ X h ⟨G, _, _, π, ρ, hπ, hρ, e, compat⟩

  -- group partition: fibers of π are the geometric components
  let c := fun i => {x : GL n ℂ | ∃ hx : x ∈ X.group, π ⟨x, hx⟩ = i}
  have cf (x : X.group) : x.val ∈ c (π x) := ⟨x.prop, rfl⟩
  have cu (x) : x ∈ X.group ↔ ∃ i, x ∈ c i := by
    exact ⟨fun hx => ⟨_, cf ⟨x, hx⟩⟩, by rintro ⟨_, hx, -⟩; exact hx⟩
  have ce (x : X.group) : c (π x) = X.componentOf x := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨hy, he⟩
      exact (e x ⟨y, hy⟩).mp he.symm
    · intro hy
      have hyy : y ∈ X.group := @connectedComponentIn_subset _ (zariski _) _ _ y hy
      exact ⟨hyy, ((e x ⟨y, hyy⟩).mpr hy).symm⟩
  have c1 : c 1 = (X.mt RI.hod : Set (GL n ℂ)) := by
    rw [← map_one π, ce, OneMemClass.coe_one, h.components.component X.group.one_mem]
    ext x; simp
  have cone : (1 : GL n ℂ) ∈ c 1 := c1.symm ▸ (X.mt RI.hod).one_mem

  have cm (i) : modelPoints ℚ (c i) ℂ = c i := by
    obtain ⟨x, rfl⟩ := hπ i
    rw [ce]
    exact h.components.component_over_Q x.prop
  have cirr (i) : ZIrreducible (c i) := by
    obtain ⟨x, rfl⟩ := hπ i
    rw [ce, componentOf, ← smul_zIdentityComponent_eq x.prop]
    exact (zIsComponent_smul_zIdentityComponent x.prop).irreducible
  have cd (i) : DefinedOver ℚ (c i) := by
    rw [← cm i, modelPoints_complex]
    exact definedOver_zClosureOver
  have cdis {i j} (hne : i ≠ j) : Disjoint (c i) (c j) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hne rfl
  have c_mul {i j x y} (hx : x ∈ c i) (hy : y ∈ c j) : x * y ∈ c (i * j) := by
    obtain ⟨hx, rfl⟩ := hx
    obtain ⟨hy, rfl⟩ := hy
    rw [← map_mul]; exact cf _
  have c_inv {i x} (hx : x ∈ c i) : x⁻¹ ∈ c i⁻¹ := by
    obtain ⟨_, rfl⟩ := hx
    rw [← map_inv]; exact cf _

  -- torsor partition: translate the fibers
  let d := fun i => X.P • c i
  have de {i x} : x ∈ d i ↔ X.P⁻¹ * x ∈ c i := Set.mem_smul_set_iff_inv_smul_mem
  have d1 : d 1 = zClosureOver qbar {X.P} := by
    rw [h.period.generic_qbar]
    ext
    rw [de, c1]; rfl
  have d_mul {i j x y} (hx : x ∈ d i) (hy : y ∈ c j) : x * y ∈ d (i * j) := by
    rw [de, ← mul_assoc]
    exact c_mul (de.mp hx) hy
  have dd (i) : DefinedOver qbar (d i) := by
    rintro σ hσ _ ⟨y, hy, rfl⟩
    change twist σ (X.P * y) ∈ d i
    rw [twist_mul]
    have hP : twist σ X.P ∈ d 1 := by
      rw [d1]
      exact definedOver_zClosureOver _ hσ (subset_zClosureOver (Set.mem_singleton _))
    simpa using d_mul hP (cd i σ (.rat _) hy)
  have dz (i) : ZClosed (d i) := by
    have : ZClosed (c i) := by rw [← cm i, modelPoints_complex]; exact zClosed_zClosureOver
    rw [show d i = (X.P⁻¹ * ·) ⁻¹' c i from Set.ext fun _ => de]
    exact this.preimage (regular_const.mul regular_id)
  have di (i) : ZIrreducible (d i) := (cirr i).image (regular_const.mul regular_id)
  have du (x) : x ∈ zClosureOver K {X.P} ↔ ∃ i, x ∈ d i := by
    rw [h.period.generic]
    simpa only [Set.mem_ofPred_eq, de] using cu (X.P⁻¹ * x)

  -- thus these split even on models
  have Dt : Components qbar (zClosureOver K {X.P}) d := by
    have hD : DefinedOver qbar (zClosureOver K {X.P}) := by
      intro σ hσ x hx
      obtain ⟨i, hi⟩ := (du x).mp hx
      exact (du _).mpr ⟨_, dd i σ hσ hi⟩
    refine Components.of_partition (zClosed_zClosureOver.modelPoints_complex hD)
      (fun i => (dz i).modelPoints_complex (dd i)) di du ?_
    exact fun _ _ hne => Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (cdis hne) (de.mp hx) (de.mp hy)
  have Ct : Components ℚ (X.group : Set (GL n ℂ)) c :=
    Components.of_partition h.components.group_over_Q cm cirr cu (fun _ _ h => cdis h)
  refine ⟨G, inferInstance, ρ, c, d, Ct, cone, c1, hρ, ?_, ?_, ?_, Dt, d1, ?_⟩
  · intro ℓ σ
    rw [compat ℓ]
    let f := (Arith.Local.stdEmb ℓ).toRatAlgHom
    apply (modelPoints.map_mem_iff f.injective).mp
    rw [cm]
    change GeneralLinearGroup.map (Arith.Local.stdEmb ℓ) _ ∈ _
    rw [h.etale.map_rhoAdic]
    exact cf _
  · intro A _ _ i j x y hx hy
    exact (cd i).modelPoints_mul (fun _ ha _ hb => c_mul ha hb) hx hy
  · intro A _ _ i x hx
    exact modelPoints_inv (fun _ => c_inv) hx
  · intro A _ _ i j x y hx hy
    exact (dd i).modelPoints_mul (fun _ ha _ hb => d_mul ha hb) hx hy

end OAI.NumberTheory.Transcendence.Groups.RSys
