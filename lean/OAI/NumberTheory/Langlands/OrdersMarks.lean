module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Product
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Marker
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Frac
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under

/-! # Orders of a single marker -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.HeckeLFunctions TopologicalSpace PrimeSpectrum
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display

variable {k : Type} [CommRing k] {D : Display k} {X : Type} [TopologicalSpace X]
variable (M : Marks X D)

/-- The order ideals of a single marker. Used for the unary theorem of Paper 2. -/
abbrev orders : Orders D C_c(X, ℝ) where
  S := Compacts X
  support := ccSupport
  patch := M.patch
  ideal := M.frac

/-- Orders restricted to an open permission. -/
abbrev ordersOn (U : Set X) : Orders D (CcOn U) where
  S := CompactsOn U
  support := ccSupportOn
  patch s := M.patch s.val
  ideal s p := M.frac s.val p.val

namespace Fracs

variable {M} (h : M.Fracs)
include h

lemma ord_full {a : Pattern X} {Y : D.Test}
    (he : (M.patch a.foot).on Y = ⊤) : (M.ord a).on Y = ⊤ := by
  rw [← h.patch a] at he
  exact (affD_eq_top_iff _).mp he

omit h in
private lemma tsupport_le {p q : C_c(X, ℝ)} (he : |p| ≤ |q|) :
    tsupport p ⊆ tsupport q :=
  closure_mono (fun x hx heq => hx (by
    have : |p x| ≤ |q x| := he x
    simpa only [heq, abs_zero, abs_nonpos_iff] using this))

lemma orders_law : M.orders.Law where
  zero_fits s := by
    change tsupport (0 : X → ℝ) ⊆ _
    simp
  add_fits hp hq := (tsupport_add _ _).trans (Set.union_subset hp hq)
  smul_fits c hp := (tsupport_smul_subset_right (fun _ => c) _).trans hp
  fits_abs_le hp he := (tsupport_le he).trans hp
  patch_bot := h.patch_bot
  patch_anti := h.patch_anti
  ideal_add hp hq := h.frac_add hp hq
  ideal_anti hp hq := h.frac_anti hp hq
  enlarge {s t p} st hp := by
    change _ * M.frac t 0 = _
    rw [h.frac_zero]
    exact (h.frac_monoSet hp st).symm
  ordinary s := (h.frac_zero s).le.trans (Eqn.frac_le_one _)
  full {s p Y} he hp := by
    apply h.frac_anti hp ((tsupport_le (abs_abs p).le).trans hp) (le_abs_self p) Y
    have ha := (tsupport_le (abs_abs p).le).trans hp
    rw [h.frac_nonneg ha (abs_nonneg _), ← (algebraMap Y.base.unop _).map_one]
    apply Eqn.mem_frac_of_mem
    rw [h.ord_full (by rwa [Pattern.foot_bulge ha])]
    exact trivial

lemma ordersOn_law (U : Set X) : (M.ordersOn U).Law := by
  let := h.orders_law
  exact {
    zero_fits s := Orders.Law.zero_fits (L := M.orders) s.val
    add_fits {s p q} hp hq :=
      Orders.Law.add_fits (L := M.orders) (p := p.val) (q := q.val) (s := s.val) hp hq
    smul_fits {s p} c hp :=
      Orders.Law.smul_fits (L := M.orders) (p := p.val) (s := s.val) c hp
    fits_abs_le {s p q} hq hp :=
      Orders.Law.fits_abs_le (L := M.orders) (p := p.val) (q := q.val) (s := s.val) hq hp
    patch_bot := h.patch_bot
    patch_anti {_ _} he := h.patch_anti he
    ideal_add hp hq := h.frac_add hp hq
    ideal_anti hp hq := h.frac_anti hp hq
    enlarge {s t p} st hp :=
      Orders.Law.enlarge (L := M.orders) (p := p.val) (s := s.val) (t := t.val) st hp
    ordinary s := Orders.Law.ordinary (L := M.orders) s.val
    full {s p Y} he hp := Orders.Law.full (L := M.orders) (s := s.val) (p := p.val) he hp
  }

variable {Y : D.Test}

lemma patch_le_basic {b : Pattern X} {g : Y.base.unop}
    (hd : ∀ x ∈ (M.ord b).on Y, g ∣ x) :
    (M.patch b.foot).on Y ≤ basicOpen g := by
  rw [← h.patch, ← affD_span_singleton]
  exact affD_mono (fun _ hx => Ideal.mem_span_singleton.mpr (hd _ hx))

lemma basic_le_patch {a : Pattern X} {g : Y.base.unop}
    (hg : g ∈ (M.ord a).on Y) :
    basicOpen g ≤ (M.patch a.foot).on Y := by
  rw [← h.patch]
  exact basicOpen_le_affD hg

lemma orders_gate {s : M.orders.S} {p}
    (hp : M.orders.Fits s p) (hp₀ : 0 ≤ p)
    {g : Y.base.unop}
    (hg : g ∈ (M.ord (.bulge s p)).on Y)
    (h' : ∃ t, (M.patch t).on Y ≤ basicOpen g) :
    M.orders.Gate s p Y g where
  fit := hp
  mem := by
    change _ ∈ (M.frac s p).on Y
    rw [h.frac_nonneg hp hp₀]
    exact Eqn.mem_frac_of_mem hg
  small := by
    simpa only [Pattern.foot_bulge hp] using h.basic_le_patch hg
  large := h'

lemma ordersOn_gate {U : Set X} {s : CompactsOn U} {p}
    (hp : (M.ordersOn U).Fits s p) (hp₀ : 0 ≤ p)
    {g : Y.base.unop}
    (hg : g ∈ (M.ord (.bulge s.val p.val)).on Y)
    (h' : ∃ t : CompactsOn U, (M.patch t.val).on Y ≤ basicOpen g) :
    (M.ordersOn U).Gate s p Y g := by
  obtain ⟨t, ht⟩ := h'
  have := h.orders_gate (p := p.val) hp hp₀ hg ⟨t.val, ht⟩
  exact ⟨hp, this.mem, this.small, t, ht⟩

variable [LocallyCompactSpace X] [T2Space X]

lemma orders_gates : M.orders.Gates := by
  intro Y s p hp hp₀
  obtain ⟨b, hb⟩ := (Pattern.bulge s p).exists_envelope
  obtain ⟨g, hg, hd⟩ := h.sandwich Y hb
  exact ⟨g, h.orders_gate hp hp₀ hg ⟨_, h.patch_le_basic hd⟩⟩

lemma ordersOn_gates {U : Set X} (hU : IsOpen U) : (M.ordersOn U).Gates := by
  intro Y s p hp hp₀
  have hs : (Pattern.bulge s.val p.val).carrier ⊆ U := Set.union_subset s.2 p.2
  obtain ⟨b, hb, hb'⟩ := (Pattern.bulge s.val p.val).exists_envelope_under
    (fun x _ => x ∈ U) (fun _ _ _ _ _ => id) (fun x hx => ⟨_, lt_add_one _, hU.mem_nhds (hs hx)⟩)
  obtain ⟨g,hg,hd⟩ := h.sandwich Y hb

  exact ⟨g, h.ordersOn_gate hp hp₀ hg ⟨⟨b.foot, fun x => hb' x⟩, h.patch_le_basic hd⟩⟩

end Fracs

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission

open FundamentalCurve Sites

variable {k : Type} [CommRing k] {D : Display k}
variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]

/-- Family of markers on a display. -/
abbrev Marking (P : Permission Z) (Y : Type) [TopologicalSpace Y] (D : Display k) :=
  (i : P.Marker) → Marks (i.Space Y) D

variable {P : Permission Z}

namespace Marking

variable (M : P.Marking Y D)

abbrev parts : Orders.Parts D (P.Dvs Y) (fun i : P.Marker => i.Part Y) where
  orders i := (M i).ordersOn _
  proj i := i.proj Y

/-- The product orders for a permission. -/
abbrev orders : Orders D (P.Dvs Y) :=
  M.parts.product

lemma supports : M.orders.S = P.Support Y := rfl

lemma fits {s : P.Support Y} {p} :
    M.orders.Fits s p ↔ ∀ i, ccSupportOn (i.proj Y p) ≤ s i := Iff.rfl


lemma ordLaws (h : ∀ i, (M i).Fracs) : ∀ i, (M.parts.orders i).Law :=
  fun i => (h i).ordersOn_law _

lemma orders_law (h : ∀ i, (M i).Fracs) : M.orders.Law :=
  letI := M.ordLaws h
  M.parts.law (fun _ => Marker.proj_mono _ _) (fun _ => Marker.proj_abs _ _)

lemma orders_gates [LocallyCompactSpace Z] [LocallyCompactSpace Y] [T2Space Z] [T2Space Y]
    (h : ∀ i, (M i).Fracs) : M.orders.Gates :=
  M.parts.gates (fun _ => Marker.proj_mono _ _)
    (fun i => (h i).ordersOn_gates (i.open_region Y))

/-- To pull a single marker into these product orders, it suffices to factor through
one target marker. -/
lemma comparable_to_marker {E : Display k} {R : Type} [AddCommGroup R] [Module ℝ R] [Lattice R]
    {L : Orders E R} {F : DisplayMap D E} (h : ∀ i, (M i).Fracs)
    (i : P.Marker) {f : R →ₗ[ℝ] i.Part Y} (hf : L.Comparable (M.parts.orders i) F f) :
    L.Comparable M.orders F ((i.incl Y).comp f) :=
  letI := M.ordLaws h
  M.parts.comparable_to_factor i hf (fun _ => i.proj_incl _ _)
    (fun _ ne _ => Marker.proj_incl_of_ne ne _) ((i.incl_mono Y).comp hf.mono)

end Marking

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission
