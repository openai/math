module
public import OAI.NumberTheory.ShaAV.PV.ProdMap
import OAI.NumberTheory.ShaAV.PV.Rank
import OAI.NumberTheory.ShaAV.PV.Biforms
import OAI.NumberTheory.ShaAV.PV.Basepoint

/-!
# Closed projection

For a fiber missing a closed set `s`, specialize its vanishing forms; these specialization
spaces are full in high degree by projective Nullstellensatz. Fullness in a fixed degree
persists on an open set by rank minors.
-/

public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open Filter

variable (X Y : PV) (s : Set (X × Y))

/-- Restrict to a fiber the degree-d forms vanishing on s. -/
private def spec (y : Y) (d : ℕ) : Submodule ℂ (X → ℂ) :=
  ((X.prod Y).forms d ⊓
    LinearMap.ker (precomp (Subtype.val : s → X × Y)).toLinearMap).map
    (precomp (fun x => (x, y))).toLinearMap

private theorem mem_spec {y : Y} {d : ℕ} {f : X → ℂ} :
    f ∈ spec X Y s y d ↔ ∃ p ∈ (X.prod Y).forms d,
      (∀ z ∈ s, p z = 0) ∧ (fun x => p (x, y)) = f := by
  constructor
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨p, hp, fun z hz => congrFun (LinearMap.mem_ker.mp h) ⟨z, hz⟩, rfl⟩
  · rintro ⟨p, hp, h, rfl⟩
    exact ⟨p, ⟨hp, LinearMap.mem_ker.mpr (funext fun z => h z z.property)⟩, rfl⟩

private theorem spec_le (y : Y) (d : ℕ) : spec X Y s y d ≤ X.forms d := by
  intro f hf
  obtain ⟨p, hp, -, rfl⟩ := (mem_spec X Y s).mp hf
  exact X.restrict_left_mem Y hp y

private theorem form_one_at (x : X) (d : ℕ) :
    ∃ f ∈ X.forms d, f x = 1 :=
  ⟨X.var (X.lead x) ^ d,
    by simpa using X.pow_mem (X.var_mem (X.lead x)) d,
    by simp [var]⟩

private theorem full_iff (hs : (X.prod Y).IsClosed s) (y : Y) :
    (∃ d, X.forms d ≤ spec X Y s y d) ↔ y ∉ Prod.snd '' s := by
  constructor
  · rintro ⟨d, le⟩ ⟨⟨x, y⟩, hz, rfl⟩
    obtain ⟨f, hf, hx⟩ := form_one_at X x d
    obtain ⟨p, -, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact one_ne_zero (hx.symm.trans (van _ hz))
  · intro hy
    apply (X.eventually_forms_le (spec X Y s y) _ _).exists
    · intro m n
      refine Submodule.mul_le.mpr fun f hf g hg => (mem_spec X Y s).mpr ?_
      obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp hf
      obtain ⟨q, hq, e⟩ := form_one_at Y y n
      exact ⟨_, (X.prod Y).mul_mem hp (X.prod_mem Y hg hq),
        fun z hz => mul_eq_zero_of_left (van z hz) _,
        funext fun x => by simp [e]⟩
    · letI : TopologicalSpace (X × Y) := (X.prod Y).top
      intro x
      have hx : (x, y) ∈ sᶜ := fun h => hy ⟨_, h, rfl⟩
      obtain ⟨d, p, hp, hxy, hsub⟩ := (X.prod Y).mem_nhds.mp (hs.isOpen_compl.mem_nhds hx)
      refine ⟨d, _, (mem_spec X Y s).mpr ⟨p, hp, ?_, rfl⟩, X.restrict_left_mem Y hp y, hxy⟩
      exact fun z hz => not_not.mp fun h => hsub h hz

/-- Projection to the second factor is closed. -/
theorem isClosedMap_snd :
    @IsClosedMap (X × Y) Y (X.prod Y).top Y.top Prod.snd := by
  letI := Y.top
  intro s hs
  refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  obtain ⟨d, le⟩ := (full_iff X Y s hs y).mpr hy
  have near : ∀ᶠ t in Y.nhds y, spec X Y s t d = X.forms d := by
    refine Y.eventually_submodule_eq (d := d) _ _ (fun t => spec_le X Y s t d) ?_
    intro f hf
    obtain ⟨p, hp, van, rfl⟩ := (mem_spec X Y s).mp (le hf)
    exact ⟨fun t x => p (x, t), fun _ => (mem_spec X Y s).mpr ⟨p, hp, van, rfl⟩,
      X.restrict_right_mem Y hp, rfl⟩
  exact mem_of_superset near fun t ht => (full_iff X Y s hs t).mp ⟨d, ge_of_eq ht⟩

variable {X Y} {φ : X → Y}

/-- Regular maps of classical projective algebraic sets are closed. -/
theorem Reg.isClosed_image (r : X.Reg Y φ) {u : Set X} (h : X.IsClosed u) :
    Y.IsClosed (φ '' u) := by
  letI := X.top
  letI : TopologicalSpace (X × Y) := (X.prod Y).top
  have e : φ '' u = Prod.snd '' (Prod.fst ⁻¹' u ∩ {z | φ z.1 = z.2}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, φ x), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, e⟩, rfl⟩
      exact ⟨z.1, hz, e⟩
  rw [e]
  exact X.isClosedMap_snd Y _
    ((h.preimage (X.reg_fst Y).continuous).inter r.isClosed_graph)

theorem Reg.isClosedMap (r : X.Reg Y φ) :
    @IsClosedMap X Y X.top Y.top φ :=
  fun _ => r.isClosed_image

theorem Reg.isClosed_range (r : X.Reg Y φ) : Y.IsClosed (Set.range φ) := by
  letI := X.top
  rw [← Set.image_univ]
  exact r.isClosed_image isClosed_univ

end SAV.PV
