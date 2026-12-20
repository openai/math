module
public import OAI.NumberTheory.ShaAV.PV.Regular

/-!
# Line bundles in pointwise frames

All fibres are ℂ as vector spaces: think of a line bundle with a chosen basis
at *every point separately*. This convention allows literal multiplication and
division of section values and line bundles. Isomorphism and passage to classes
will be treated separately.

A local frame is represented by a function to ℂ, nonzero near a given point.
Its class at that point is taken modulo regular units. A `Line` is such a class
at each point, locally simultaneously representable. This simply encodes local
frames with regular-unit transition functions.

The implementation via frame classes is hidden past this file.
-/

public section
noncomputable section

namespace SAV.PV
open Filter

variable {X : PV}

private theorem val_ne (u : (X → ℂ)ˣ) (x : X) : u.val x ≠ 0 :=
  (u.isUnit.map (Pi.evalRingHom (fun _ => ℂ) x)).ne_zero

private def regularUnits (X : PV) (x : X) : Subgroup (X → ℂ)ˣ where
  carrier := {u | X.RegAt x u.val}
  one_mem' := RegAt.one ..
  mul_mem' {u v} hu hv := RegAt.mul hu hv
  inv_mem' {u} hu := by
    change X.RegAt x _
    rw [Units.val_inv_eq_inv_val]
    exact RegAt.inv hu (val_ne u x)

private def code (X : PV) (x : X) :
    (X → ℂ)ˣ →* (X → ℂ)ˣ ⧸ regularUnits X x :=
  QuotientGroup.mk' _

private theorem code_eq (x : X) (u v : (X → ℂ)ˣ) :
    code X x u = code X x v ↔ X.RegAt x (u.val / v.val) := by
  unfold code
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, ← Units.val_div_eq_div_val]
  rfl

private def coherent (X : PV) :
    Subgroup (∀ x : X, (X → ℂ)ˣ ⧸ regularUnits X x) where
  carrier := {c | ∀ x, ∃ u, ∀ᶠ y in X.nhds x, code X y u = c y}
  one_mem' x := ⟨1, Eventually.of_forall (fun y => map_one (code X y))⟩
  mul_mem' {a b} ha hb x := by
    obtain ⟨u, hu⟩ := ha x
    obtain ⟨v, hv⟩ := hb x
    exact ⟨u * v, (hu.and hv).mono fun y ⟨hy, hy'⟩ => by
      rw [map_mul, hy, hy', Pi.mul_apply]⟩
  inv_mem' {a} ha x := by
    obtain ⟨u, hu⟩ := ha x
    exact ⟨u⁻¹, hu.mono fun y hy => by rw [map_inv, hy, Pi.inv_apply]⟩

/-- Line bundles with pointwise bases. See file documentation. -/
def Line (X : PV) : Type := coherent X

@[no_expose] instance : CommGroup X.Line := inferInstanceAs (CommGroup (coherent X))

namespace Line

private def val (L : X.Line) : ∀ x : X, (X → ℂ)ˣ ⧸ regularUnits X x :=
  (show coherent X from L).val

/-- Regularity of a section at a point. Section values are scalars, via the
pointwise bases; no compatibility condition is put on the bases. -/
def RegAt (L : X.Line) (x : X) (f : X → ℂ) : Prop :=
  ∀ u, code X x u = L.val x → X.RegAt x (f / u.val)

variable {L M : X.Line} {x : X} {f g : X → ℂ}

private theorem test {u : (X → ℂ)ˣ} (hu : code X x u = L.val x) :
    L.RegAt x f ↔ X.RegAt x (f / u.val) := by
  refine ⟨fun h => h u hu, fun h v hv => ?_⟩
  have he : f / v.val = f / u.val * (u.val / v.val) :=
    funext fun y => (div_mul_div_cancel₀ (val_ne u y)).symm
  rw [he]
  exact h.mul ((code_eq ..).mp (hu.trans hv.symm))

private theorem coherent_val (L : X.Line) (x : X) :
    ∃ u, ∀ᶠ y in X.nhds x, code X y u = L.val y :=
  (show coherent X from L).property x

private theorem exists_code (L : X.Line) (x : X) :
    ∃ u, code X x u = L.val x := by
  letI := X.top
  obtain ⟨u, h⟩ := L.coherent_val x
  exact ⟨u, h.self_of_nhds⟩

theorem exists_frame (L : X.Line) (x : X) :
    ∃ f, L.RegAt x f ∧ f x ≠ 0 := by
  obtain ⟨u, h⟩ := L.exists_code x
  refine ⟨u.val, (test h).mpr ?_, val_ne u x⟩
  rw [u.isUnit.div_self]
  exact PV.RegAt.one ..

theorem regAt_one : (1 : X.Line).RegAt x f ↔ X.RegAt x f := by
  have h : code X x 1 = (1 : X.Line).val x := map_one (code X x)
  rw [test h, Units.val_one, div_one]

theorem RegAt.congr (hf : L.RegAt x f) (he : f =ᶠ[X.nhds x] g) :
    L.RegAt x g :=
  fun u hu => (hf u hu).congr (he.div (EventuallyEq.refl ..))

theorem RegAt.eventually (hf : L.RegAt x f) :
    ∀ᶠ y in X.nhds x, L.RegAt y f := by
  letI := X.top
  obtain ⟨u, h⟩ := L.coherent_val x
  exact (h.and (hf u h.self_of_nhds).eventually).mono fun y ⟨hu, hfy⟩ =>
    (test hu).mpr hfy

theorem RegAt.nz (hf : L.RegAt x f) (hne : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 := by
  obtain ⟨u, hu⟩ := L.exists_code x
  exact ((hf u hu).eventually_ne (div_ne_zero hne (val_ne u x))).mono
    fun _ hy => (div_ne_zero_iff.mp hy).1

theorem RegAt.zero (L : X.Line) (x : X) : L.RegAt x 0 := by
  intro u _
  rw [show 0 / u.val = 0 from funext fun _ => zero_div _]
  exact PV.RegAt.zero ..

theorem RegAt.add (hf : L.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f + g) := by
  intro u hu
  rw [show (f + g) / u.val = f / u.val + g / u.val from funext fun _ => add_div ..]
  exact (hf u hu).add (hg u hu)

theorem RegAt.mul (hf : L.RegAt x f) (hg : M.RegAt x g) :
    (L * M).RegAt x (f * g) := by
  obtain ⟨u, hu⟩ := L.exists_code x
  obtain ⟨v, hv⟩ := M.exists_code x
  have h : code X x (u * v) = (L * M).val x := by rw [map_mul, hu, hv]; rfl
  rw [test h, Units.val_mul, mul_div_mul_comm]
  exact (hf u hu).mul (hg v hv)

theorem RegAt.inv (hf : L.RegAt x f) (hne : f x ≠ 0) :
    (L⁻¹).RegAt x f⁻¹ := by
  obtain ⟨u, hu⟩ := L.exists_code x
  have h : code X x u⁻¹ = (L⁻¹).val x := by rw [map_inv, hu]; rfl
  rw [test h, Units.val_inv_eq_inv_val, ← inv_div']
  exact (hf u hu).inv (div_ne_zero hne (val_ne u x))

private theorem patch (h : ∀ᶠ y in X.nhds x, f y ≠ 0) :
    ∃ u : (X → ℂ)ˣ, f =ᶠ[X.nhds x] u.val := by
  classical
  let g y := if f y = 0 then 1 else f y
  have hg y : g y ≠ 0 := by by_cases e : f y = 0 <;> simp [g, e]
  let u := Units.mkOfMulEqOne g g⁻¹ (funext fun y => mul_inv_cancel₀ (hg y))
  exact ⟨u, h.mono fun _ hy => (if_neg hy).symm⟩

private theorem regAt_unit (u : (X → ℂ)ˣ) :
    L.RegAt x u.val ↔ code X x u = L.val x := by
  obtain ⟨v, hv⟩ := L.exists_code x
  rw [test hv, ← code_eq, hv]

/-- To check equality of lines, produce common local frames. -/
theorem ext (h : ∀ x, ∃ f, L.RegAt x f ∧ M.RegAt x f ∧ f x ≠ 0) : L = M := by
  apply Subtype.ext
  change L.val = M.val
  funext x
  obtain ⟨f, hf, hf', hne⟩ := h x
  obtain ⟨u, hu⟩ := patch (hf.nz hne)
  rw [← (regAt_unit u).mp (hf.congr hu), ← (regAt_unit u).mp (hf'.congr hu)]

/-- Produce a line from local frames `t x` about each `x`. -/
theorem exists_line (t : X → X → ℂ)
    (hne : ∀ x, ∀ᶠ y in X.nhds x, t x y ≠ 0)
    (h : ∀ x, ∀ᶠ y in X.nhds x, X.RegAt y (t x / t y)) :
    ∃ L : X.Line, ∀ x, L.RegAt x (t x) := by
  letI := X.top
  choose u hu using fun x => patch (hne x)
  let c (x : X) := code X x (u x)
  have hc : c ∈ coherent X := by
    intro x
    refine ⟨u x, ?_⟩
    filter_upwards [h x, eventually_eventually_nhds.mpr (hu x)] with y hy he
    exact (code_eq ..).mpr (hy.congr (EventuallyEq.div he (hu y)))
  let L : X.Line := ⟨c, hc⟩
  have hx (x : X) : L.RegAt x (u x).val := (regAt_unit _).mpr rfl
  exact ⟨L, fun x => (hx x).congr (hu x).symm⟩

end Line

end SAV.PV
