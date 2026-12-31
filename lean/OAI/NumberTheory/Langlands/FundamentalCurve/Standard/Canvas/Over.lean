module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Band
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Bands over field covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shape

variable {k : Type} [Field k] (C : Canvas k) {i j : Shape}
  (H : OpenSubgroup C.K)

/-- The field occurs at this stage. -/
def Has (i : Shape) : Prop :=
  (C.pi i).ker ≤ H.toSubgroup

theorem has_left : C.Has H left :=
  fun x h => (show x = 1 from h) ▸ H.one_mem

theorem has_mid (S) : C.Has H (mid S) :=
  C.has_left H

theorem has_right_iff (S) : C.Has H (right S) ↔
    C.D.circles.inertia S.val ≤ H.toSubgroup :=
  ⟨fun h _ hx => h ((C.D.circles.proj_eq_one _ _).mpr hx),
    fun h _ hx => h ((C.D.circles.proj_eq_one _ _).mp hx)⟩

theorem has_mono (h : ok i j) (p : C.Has H j) : C.Has H i := by
  intro x hx
  change C.pi i x = 1 at hx
  apply p
  change C.pi j x = 1
  rw [← C.send_pi h, hx, map_one]

/-- On the plain nodes this is H with the discrete topology; on the right,
when H occurs, this is H/I_S as subgroup of K/I_S. -/
def over (i : Shape) : Subgroup (C.Band i) :=
  H.toSubgroup.map (C.pi i)

def on (i : Shape) : H →* C.over H i :=
  ((C.pi i).comp H.toSubgroup.subtype).codRestrict _ (fun x => ⟨_, x.property, rfl⟩)
@[simp] theorem val_on (i : Shape) (x) : (C.on H i x).val = C.pi i x := rfl

theorem on_surjective (i) : Function.Surjective (C.on H i) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem on_right_quotient (S) : Topology.IsQuotientMap (C.on H (right S)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  have h : Continuous (C.on H (right S)) :=
    ((C.proj S).continuous.comp continuous_subtype_val).subtype_mk _
  exact h.isClosedMap.isQuotientMap h (C.on_surjective H _)

variable {H} {H' : OpenSubgroup C.K}

/-- Comparison, allowing a field extension. -/
def overMap (h : ok i j) (e : H ≤ H') :
    C.over H i →ₜ* C.over H' j where
  toMonoidHom := ((C.send h).toMonoidHom.comp (C.over H i).subtype).codRestrict _ (by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨x, e hx, (C.send_pi h _).symm⟩)
  continuous_toFun := ((C.send h).continuous.comp continuous_subtype_val).subtype_mk _

theorem overMap_on (h : ok i j) (e : H ≤ H') (x : H) :
    C.overMap h e (C.on H i x) = C.on H' j ⟨x.val, e x.property⟩ :=
  Subtype.ext (C.send_pi h _)
theorem overMap_surjective (H) (h : ok i j) :
    Function.Surjective (C.overMap h (H := H) le_rfl) := by
  intro x
  obtain ⟨x,rfl⟩ := C.on_surjective H _ x
  exact ⟨_, C.overMap_on h le_rfl x⟩

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Image criterion on coefficients (continuous homomorphisms into G). -/
def Appears (f : H →* G) (i : Shape) : Prop :=
  ∃ g : C.over H i →ₜ* G, ∀ x, g (C.on H i x) = f x

theorem appears_left (f : H →* G) : C.Appears f left := by
  have h : (C.on H left).ker ≤ f.ker := fun x hx => by
    have : x = 1 := Subtype.ext (congrArg (fun y : C.over H left => y.val) (show C.on H left x = 1 from hx))
    exact this ▸ f.ker.one_mem
  refine ⟨⟨(C.on H left).liftOfSurjective (C.on_surjective H _) ⟨f,h⟩, ?_⟩, ?_⟩
  · have : DiscreteTopology (C.Band left) := inferInstanceAs (DiscreteTopology C.Delta)
    exact continuous_of_discreteTopology
  · exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _

theorem appears_mid (f : H →* G) (S) : C.Appears f (mid S) :=
  C.appears_left f

theorem appears_right_ker (f : H →* G) (S) :
    C.Appears f (right S) ↔ Continuous f ∧ (C.on H (right S)).ker ≤ f.ker := by
  have q := C.on_right_quotient H S
  constructor
  · rintro ⟨g,e⟩
    refine ⟨(g.continuous.comp q.continuous).congr e, fun x hx => ?_⟩
    rw [MonoidHom.mem_ker] at *
    rw [← e, hx, map_one]
  rintro ⟨cf,h⟩
  let g := (C.on H (right S)).liftOfSurjective q.surjective ⟨f,h⟩
  have e : ∀ x, g (C.on H (right S) x) = f x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
  exact ⟨⟨g,q.continuous_iff.mpr (cf.congr (fun x => (e x).symm))⟩, e⟩

def Kills (f : H →* G) (S : Cof) : Prop :=
  ∀ x : H, x.val ∈ C.D.circles.fixers S.val → f x = 1

theorem appears_right_iff [T2Space G] (f : H →* G) {S} (h : C.Has H (right S)) :
    C.Appears f (right S) ↔ Continuous f ∧ C.Kills f S := by
  rw [appears_right_ker]
  apply and_congr_right
  intro cf
  have e (x : H) : x ∈ (C.on H (right S)).ker ↔ x.val ∈ C.D.circles.inertia S.val :=
    MonoidHom.mem_ker.trans (Subtype.ext_iff.trans (C.D.circles.proj_eq_one ..))
  refine ⟨fun a x hx => a ((e x).mpr (C.D.circles.generate _ hx)), fun a => ?_⟩
  have le := (C.has_right_iff H S).mp h
  have c : IsClosed (f.ker.map H.toSubgroup.subtype : Set C.K) :=
    H.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq cf continuous_const)
  have lt := (C.D.circles.inertia_le _ _ c).mpr (fun x hx =>
    ⟨⟨x, le (C.D.circles.generate _ hx)⟩, a _ hx, rfl⟩)
  intro x hx
  obtain ⟨y, hy, w⟩ := lt ((e x).mp hx)
  rwa [← show y = x from Subtype.ext w]
/-- Whether a coefficient at stage i is in the image of pullback
along a comparison with target j. Combined with the formulas for Appears,
this includes preservation and reflection of continuity as coefficients on H. -/
theorem appears_map (g : C.over H i →ₜ* G) (h : ok i j) :
    C.Appears (g.toMonoidHom.comp (C.on H i)) j ↔
      ∃ u : C.over H j →ₜ* G, u.comp (C.overMap h le_rfl) = g := by
  apply exists_congr
  intro u
  constructor
  · intro e
    ext y
    obtain ⟨x,rfl⟩ := C.on_surjective H _ y
    exact (congrArg u (C.overMap_on h le_rfl x)).trans (e x)
  · rintro rfl x
    exact (congrArg u (C.overMap_on h le_rfl x)).symm

section Unbased

/-- Coefficient at stage i descended from K. Useful e.g. for sheet actions. -/
theorem descend (f : C.K →ₜ* G) (h : (C.pi i).ker ≤ f.toMonoidHom.ker) :
    ∃ g : C.Band i →ₜ* G, ∀ x, g (C.pi i x) = f x := by
  cases i with
  | left | mid => exact ⟨f.comp Chop.eval, fun _ => rfl⟩
  | right S =>
    exact ⟨C.D.circles.lift S.val f (fun x hx => h ((C.D.circles.proj_eq_one ..).mpr hx)),
      C.D.circles.lift_proj _ _ _⟩

end Unbased

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
