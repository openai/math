module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FrameLens
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Depth toll anchored at the frames of a fan map
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap

open Set

open MGL Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  (s : S.FanMap) (l : S.Scope p)

/-- Canonical root labels. -/
def rootLabels : Set (l.setting Unit).D :=
  {d | ∃ x ∈ s.front, l.geometry.Blur x (d ())}

/-- The toll on actual strings and labels. -/
def toll {S' : Shape (l.roster Unit)} {C : Scene S' l.field}
    (W : ℝ → Set C.Strings) (D : ℝ) (x : C.Strings) (d : AutoSpace S.n F) : ℝ :=
  letI := (l.setting Unit).action
  lens W (s.rootLabels l) D x (fun _ => d)

/-- U is a synthetic-label set representing this land. -/
def Represents (U : letI := (l.setting Unit).action; Set (l.setting Unit).plaques.Stone) : Prop :=
  letI := (l.setting Unit).action
  ∀ d, (l.setting Unit).plaques.diagram d ∈ U ↔ d () ∈ s.land

variable [HaveLocale]

lemma rootLabels_iff (d : (l.setting Unit).D) :
    letI := l.action
    d ∈ s.rootLabels l ↔ (s.cart l).At (d ()) 1 := by
  let := l.action
  simp only [rootLabels, mem_ofPred, Plaque.Geo.Cartogram.At, l.unitK.one_mem, true_and,
    cart_front, MulOpposite.op_one, one_smul]

lemma Aligned.rootLabels {c : (l.setting Unit).Compass}
    (h : s.Aligned l c) (d : (l.setting Unit).D) :
    d ∈ s.rootLabels l ↔ d () ∈ s.land ∧ bearing l c (d ()) = 1 := by
  let := l.action
  rw [rootLabels_iff, ← cart_land s l]
  constructor
  · exact fun hd => ⟨hd.mem,h _ _ hd⟩
  · rintro ⟨hd,e⟩
    have a := (s.cart l).at_coord hd
    rwa [← e,h _ _ a]

lemma roots_iff :
    letI := (l.setting Unit).action
    ∀ (c : (l.setting Unit).Compass), s.Aligned l c → ∀ U, s.Represents l U → ∀ d,
      (l.setting Unit).plaques.diagram d ∈ c.roots U ↔ d ∈ s.rootLabels l := by
  let := (l.setting Unit).action
  intro c h U hU d
  rw [h.rootLabels, Setting.Compass.roots, mem_ofPred, hU]
  exact and_congr_right (fun _ => ⟨fun e => congrFun e (), fun e => funext (fun _ => e)⟩)

lemma toll_eq_lens {S' : Shape (l.roster Unit)} {C : Scene S' l.field}
    (W : ℝ → Set C.Strings) (D : ℝ) (x : C.Strings) (d : AutoSpace S.n F)
    (c : (l.setting Unit).Compass) (h : s.Aligned l c) {U} (hU : s.Represents l U) :
    letI := (l.setting Unit).action
    s.toll l W D x d =
      lens W (c.roots U) D x ((l.setting Unit).plaques.diagram (fun _ => d)) := by
  let := (l.setting Unit).action
  apply lens_transport
  intro j
  rw [← (l.setting Unit).plaques.diagram_smul, roots_iff s l c h U hU]

lemma Slides.toll_le {s a : S.FanMap} {g} (h : s.Slides a g)
    {S' : Shape (l.roster Unit)} {C : Scene S' l.field}
    (W : ℝ → Set C.Strings) (D : ℝ) (x : C.Strings) (d : AutoSpace S.n F) :
    s.toll l W D x d ≤ a.toll l W D x ((Offset.adel g)⁻¹ • d) := by
  let := (l.setting Unit).action
  let := l.action
  apply lens_transport_le
  intro j
  rw [rootLabels_iff,rootLabels_iff]
  intro hd
  change (a.cart l).At (MulOpposite.op (j ()) • l.geometry.shift d g) _
  rw [← l.geometry_OK.shift_smul]
  exact hd.shift l.geometry_OK h

omit [HaveLocale] in
lemma Sub.toll_le {s a : S.FanMap} (h : s.Sub a)
    {S' : Shape (l.roster Unit)} {C : Scene S' l.field}
    (W : ℝ → Set C.Strings) (D : ℝ) (x : C.Strings) (d : AutoSpace S.n F) :
    s.toll l W D x d ≤ a.toll l W D x d := by
  let := (l.setting Unit).action
  apply lens_transport_le
  rintro j ⟨x,hx,e⟩
  exact ⟨x,h hx,e⟩

/-- Invariance under noise. -/
lemma toll_blur {S' : Shape (l.roster Unit)} {C : Scene S' l.field}
    (W : ℝ → Set C.Strings) (D : ℝ) (x : C.Strings) (d : AutoSpace S.n F) (v) :
    s.toll l W D x (l.geometry.blur d v) = s.toll l W D x d := by
  let := (l.setting Unit).action
  let := l.action
  apply lens_transport
  intro j
  rw [rootLabels_iff,rootLabels_iff]
  change (s.cart l).At (MulOpposite.op (j ()) • l.geometry.blur d v) _ ↔
    (s.cart l).At (MulOpposite.op (j ()) • d) _
  rw [← l.geometry_OK.blur_smul]
  refine ⟨fun h => ?_, fun h => h.blur l.geometry_OK v⟩
  have h' := h.blur l.geometry_OK v⁻¹
  rwa [l.geometry_OK.blur_blur,mul_inv_cancel,l.geometry_OK.blur_one] at h'

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap
