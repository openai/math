module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-! # Effective Cartier ideals to line bundles -/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {L M : LineBundle R} {x : X} {s t : R.Raw}

/-- Regularity against a non-zero-divisor section. -/
lemma RegAt.div (hs : L.RegAt x s) (hr : ∀ᶠ y in 𝓝 x, s y ∈ (R y)⁰)
    (ht : (L * M).RegAt x (s * t)) : M.RegAt x t :=
  M.sheets.regAt_reflect (b := (L * M).sheets) (f := fun y a ↦ s y * a)
    (fun _ h ↦ hs.mul h)
    (hr.mono fun _ h _ _ e ↦ (mul_cancel_left_mem_nonZeroDivisors h).mp e) ht

lemma Reg.div (hs : L.Reg s) (hr : ∀ x, s x ∈ (R x)⁰)
    (ht : (L * M).Reg (s * t)) : M.Reg t :=
  fun x ↦ (hs x).div (Eventually.of_forall hr) (ht x)

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.IdealSheafData

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} {I : X.IdealSheafData}

section

variable {A : Type*} [CommRing A] {a b : A}

lemma span_le_mul_iff (ha : a ∈ A⁰) :
    Ideal.span {a} ≤ Ideal.span {a * b} ↔ IsUnit b := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change a ∈ Ideal.span {a * b} ↔ _
  rw [Ideal.mem_span_singleton, isUnit_iff_exists_inv]
  exact exists_congr fun c ↦ by
    rw [mul_assoc]
    conv_rhs => rw [← mul_cancel_left_mem_nonZeroDivisors ha, mul_one]
    exact eq_comm

lemma exists_unit_of_span_eq (ha : a ∈ A⁰) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u, IsUnit u ∧ u * a = b := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp
    (h.ge (Ideal.subset_span (Set.mem_singleton b)))
  exact ⟨c, (span_le_mul_iff ha).mp h.le, mul_comm ..⟩

end

namespace IsCartier

variable {e : X.Raw}

private lemma cover (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x})
    (x : X) : ∃ u : X.Rawˣ, X.RegAt x (↑(u⁻¹) * e) := by
  obtain ⟨s,hs,hs'⟩ := h.exists_span x
  have ex (y : X) : ∃ a, IsUnit a ∧
      (I.stalk y = Ideal.span {s y} → a * e y = s y) := by
    by_cases hy : I.stalk y = Ideal.span {s y}
    · obtain ⟨a,ha,ea⟩ := exists_unit_of_span_eq
        ((h.principal y).of_le_span (he y).le) ((he y).symm.trans hy)
      exact ⟨a,ha,fun _ ↦ ea⟩

    · exact ⟨1,isUnit_one,fun h' ↦ False.elim (hy h')⟩
  choose a ha ea using ex
  have hu : IsUnit a := Pi.isUnit_iff.mpr ha
  refine ⟨hu.unit⁻¹,?_⟩
  rw [inv_inv]
  exact hs.congr (hs'.mono fun y hy ↦ (ea y hy.1).symm)

private lemma compat {x : X} {u v : X.Rawˣ} (hr : ∀ y, e y ∈ (X.Os y)⁰)
    (hu : X.RegAt x (↑(u⁻¹) * e)) (hv : X.RegAt x (↑(v⁻¹) * e)) :
    (1 : X.Line).RegAt x ((u⁻¹).val * v.val) := by
  refine hv.line.div (Eventually.of_forall fun y ↦
    mul_mem (isUnit_apply _ _).mem_nonZeroDivisors (hr y)) ?_
  rw [one_mul]
  have eq : ↑(v⁻¹) * e * (↑(u⁻¹) * v.val) = ↑(u⁻¹) * e := by
    calc
      _ = ↑(u⁻¹) * (v.val * (↑(v⁻¹) * e)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv_cancel_left]
  exact eq.symm ▸ hu.line

lemma exists_line_reg (h : I.IsCartier) (he : ∀ x, I.stalk x = Ideal.span {e x}) :
    ∃ L : X.Line, L.Reg e := by
  let a : Atlas X.𝒪 :=
    { Frame := fun x (u : X.Rawˣ) ↦ X.RegAt x ((u⁻¹).val * e)
      cover := cover h he
      eventually := fun hx ↦ hx.eventually
      compat := fun hu hv ↦ compat
        (fun y ↦ (h.principal y).of_le_span (he y).le) hu hv }
  refine ⟨a.line,fun x ↦ ?_⟩
  obtain ⟨u,hu⟩ := a.cover x
  exact (a.regAt_line hu).frame_iff'.mpr hu

lemma exists_line (h : I.IsCartier) :
    ∃ (L : X.Line) (e : X.Raw), L.Reg e ∧ ∀ x, I.stalk x = Ideal.span {e x} := by
  choose e hr he using h.exists_stalk
  obtain ⟨L,hL⟩ := h.exists_line_reg he
  exact ⟨L,e,hL,he⟩

end IsCartier

lemma fgAt_span_line {L : X.Line} {e : X.Raw} {x : X} (h : L.RegAt x e) :
    FGAt x (fun y ↦ Ideal.span {e y}) := by
  obtain ⟨u,hu⟩ := L.exists_frame' x
  refine (fgAt_span_singleton (hu.frame_iff'.mp h)).congr
    (Eventually.of_forall fun y ↦ ?_)
  exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp (u⁻¹).isUnit y) (e y)

lemma exists_ideal_line {L : X.Line} {e : X.Raw} (h : L.Reg e) :
    ∃ I : X.IdealSheafData, ∀ x, I.stalk x = Ideal.span {e x} :=
  ⟨ofStalk _ (fun x ↦ (fgAt_span_line (h x)).qcAt), fun _ ↦ by rw [stalk_ofStalk]⟩

lemma fg_line {L : X.Line} {e : X.Raw} (h : L.Reg e)
    (he : ∀ x, I.stalk x = Ideal.span {e x}) : I.FG := by
  rw [fg_iff, funext he]
  exact fun x ↦ fgAt_span_line (h x)

lemma isCartier_line {L : X.Line} {e : X.Raw} (h : L.Reg e)
    (hr : ∀ x, e x ∈ (X.Os x)⁰) (he : ∀ x, I.stalk x = Ideal.span {e x}) :
    I.IsCartier :=
  ⟨fg_line h he, fun x ↦ ⟨_,hr x,he x⟩⟩

end AlgebraicGeometry.Scheme.IdealSheafData
