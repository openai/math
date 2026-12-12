module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BoundaryLine
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

structure Cuts (I : X.IdealSheafData) (L : X.Line) (s : X.Raw) : Prop where
  reg : L.Reg s
  stalk : ∀ x, I.stalk x = Ideal.span {s x}

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

lemma cuts_cartier (h : I.IsCartier) :
    Cuts I (cartierLine I) (cartierSection I) := by
  obtain ⟨L, s, hL⟩ := h.exists_line
  obtain ⟨a, b⟩ : (cartierLine I).Reg (cartierSection I) ∧
      ∀ x, I.stalk x = Ideal.span {cartierSection I x} :=
    Classical.epsilon_spec (p := fun p : X.Line × X.Raw =>
      p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}) ⟨(L, s), hL⟩
  exact ⟨a, b⟩

namespace Cuts

lemma isCartier (hs : Cuts I L s) (hr : ∀ x, s x ∈ (X.Os x)⁰) : I.IsCartier :=
  isCartier_line hs.reg hr hs.stalk

lemma regular (hs : Cuts I L s) (h : I.IsCartier) (x : X) :
    s x ∈ (X.Os x)⁰ :=
  (h.principal x).of_le_span (hs.stalk x).le

lemma isUnit_iff (hs : Cuts I L s) {x : X} :
    IsUnit (s x) ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk_ne_top, hs.stalk, not_ne_iff, Ideal.span_singleton_eq_top]

lemma top : Cuts (X := X) ⊤ 1 1 where
  reg := by intro x; exact LineBundle.regAt_one _ x
  stalk := by simp

lemma comap (hs : Cuts I L s) (f : Y ⟶ X) :
    Cuts (I.comap f) (f.lineMap L) (f.rawMap s) where
  reg := hs.reg.pull f
  stalk y := by rw [stalk_comap, hs.stalk, Ideal.map_span, Set.image_singleton, f.rawMap_apply]

lemma mul (hs : Cuts I L s) (ht : Cuts J M t) :
    Cuts (I * J) (L * M) (s * t) where
  reg := hs.reg.mul ht.reg
  stalk x := by
    rw [stalk_mul, hs.stalk, ht.stalk, Ideal.span_singleton_mul_span_singleton]
    rfl

lemma pow (hs : Cuts I L s) (n : ℕ) :
    Cuts (I ^ n) (L ^ n) (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; exact top
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact ih.mul hs

lemma dvd_iff (hs : Cuts I L s) (ht : Cuts J M t) (x : X) :
    s x ∣ t x ↔ J.stalk x ≤ I.stalk x := by
  rw [hs.stalk, ht.stalk, Ideal.span_singleton_le_span_singleton]

lemma exists_quotient (hs : Cuts I L s) (ht : Cuts J M t) (h : I.IsCartier)
    (hle : J ≤ I) :
    ∃ u : X.Raw, (M / L).Reg u ∧ s * u = t ∧
      ∀ x, IsUnit (u x) ↔ J.stalk x = I.stalk x := by
  choose u hu using fun x => (hs.dvd_iff ht x).mpr (stalk_mono hle x)
  have he : s * u = t := funext fun x => (hu x).symm
  refine ⟨u, hs.reg.div (hs.regular h) ?_, he, ?_⟩
  · rw [he, mul_div_cancel]
    exact ht.reg
  · intro x
    rw [← (stalk_mono hle x).ge_iff_eq, hs.stalk, ht.stalk, hu x,
      span_le_mul_iff (hs.regular h x)]

lemma exists_iso (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    ∃ u : X.Rawˣ, (M / L).Reg u.val ∧ s * u.val = t := by
  obtain ⟨u, hr, he, hu⟩ := hs.exists_quotient ht h le_rfl
  exact ⟨(Pi.isUnit_iff.mpr (fun x => (hu x).mpr rfl)).unit, hr, he⟩

lemma isomorphic (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    L.Isomorphic M :=
  have ⟨u, hr, _⟩ := hs.exists_iso ht h
  ⟨u, by rw [← hr.eq_principal, div_mul_cancel]⟩

end Cuts

lemma cartierLine_top : (cartierLine (X := X) ⊤).Isomorphic 1 :=
  (cuts_cartier isCartier_top).isomorphic Cuts.top isCartier_top

lemma cartierLine_mul (h : I.IsCartier) (h' : J.IsCartier) :
    (cartierLine (I * J)).Isomorphic (cartierLine I * cartierLine J) :=
  (cuts_cartier (h.mul h')).isomorphic ((cuts_cartier h).mul (cuts_cartier h')) (h.mul h')

lemma cartierLine_pow (h : I.IsCartier) (n : ℕ) :
    (cartierLine (I ^ n)).Isomorphic (cartierLine I ^ n) :=
  (cuts_cartier (h.pow n)).isomorphic ((cuts_cartier h).pow n) (h.pow n)

lemma cartierLine_comap (f : Y ⟶ X) (h : I.IsCartier) (h' : (I.comap f).IsCartier) :
    (cartierLine (I.comap f)).Isomorphic (f.lineMap (cartierLine I)) :=
  (cuts_cartier h').isomorphic ((cuts_cartier h).comap f) h'

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

lemma le_boundaryIdeal_iff : I ≤ boundaryIdeal D ↔ D ⊆ I.support := by
  rw [boundaryIdeal, ← le_support_iff_le_vanishingIdeal]
  exact I.support.isClosed.closure_subset_iff

lemma boundaryIdeal_antitone : Antitone (boundaryIdeal (X := X)) :=
  fun _ _ h => vanishingIdeal_antimono (closure_mono h)

lemma boundaryIdeal_of_isClosed (hD : IsClosed D) :
    boundaryIdeal D = vanishingIdeal ⟨D, hD⟩ := by
  unfold boundaryIdeal
  congr 1
  ext x
  change x ∈ closure D ↔ x ∈ D
  rw [hD.closure_eq]

lemma coe_support_boundaryIdeal (D : Set X) :
    ((boundaryIdeal D).support : Set X) = closure D :=
  rfl

lemma mem_support_boundaryIdeal (hD : IsClosed D) {x : X} :
    x ∈ (boundaryIdeal D).support ↔ x ∈ D := by
  change x ∈ ((boundaryIdeal D).support : Set X) ↔ _
  rw [coe_support_boundaryIdeal, hD.closure_eq]

lemma isUnit_boundarySection (hD : IsClosed D) (h : (boundaryIdeal D).IsCartier) {x : X} :
    IsUnit (boundarySection D x) ↔ x ∉ D := by
  rw [(cuts_boundary h).isUnit_iff, mem_support_boundaryIdeal hD]

lemma boundaryIdeal_empty : boundaryIdeal (X := X) ∅ = ⊤ := by
  rw [boundaryIdeal_of_isClosed isClosed_empty]
  exact vanishingIdeal_bot

lemma boundaryLine_empty : (boundaryLine (X := X) ∅).Isomorphic 1 := by
  rw [boundaryLine, boundaryIdeal_empty]
  exact cartierLine_top

lemma boundaryLine_union_of_mul {D' : Set X} (h : (boundaryIdeal D).IsCartier)
    (h' : (boundaryIdeal D').IsCartier)
    (e : boundaryIdeal (D ∪ D') = boundaryIdeal D * boundaryIdeal D') :
    (boundaryLine (D ∪ D')).Isomorphic (boundaryLine D * boundaryLine D') := by
  rw [boundaryLine, e]
  exact cartierLine_mul h h'

lemma boundaryLine_comap_of_eq (f : Y ⟶ X) (h : (boundaryIdeal D).IsCartier)
    (h' : (boundaryIdeal E).IsCartier)
    (e : boundaryIdeal E = (boundaryIdeal D).comap f) :
    (boundaryLine E).Isomorphic (f.lineMap (boundaryLine D)) := by
  rw [boundaryLine, e]
  exact cartierLine_comap f h (e ▸ h')

end OAI.NumberTheory.Vojta.Geometry
