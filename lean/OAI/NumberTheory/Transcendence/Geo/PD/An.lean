module

public import OAI.NumberTheory.Transcendence.Geo.PD.Local
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! # Analytification of the pairs

In particular, normal coordinates for a smooth pair, and simultaneous
coordinates showing transversality after Cartesian pullback in fixed codimension.
-/

public section
open CategoryTheory Topology Set OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} {D U X : SFT S} {i : D ⟶ X} {j : U ⟶ X}
  {d : ℕ} {s : S.pt ℂ}

lemma TruePair.closed_an (h : TruePair i j) (s : S.pt ℂ) : IsClosedEmbedding (i.an s) :=
  have := h.closed
  i.isClosedEmbedding_an s

lemma TruePair.open_an (h : TruePair i j) (s : S.pt ℂ) : IsOpenEmbedding (j.an s) :=
  have := h.openImm
  j.isOpenEmbedding_an s

lemma TruePair.range_an (h : TruePair i j) (s : S.pt ℂ) :
    Set.range (j.an s) = (Set.range (i.an s))ᶜ :=
  have := h.closed
  have := h.openImm
  by rw [j.range_an, h.range, i.range_an]; rfl

lemma PDPair.pureDim (h : PDPair i j d) (s : S.pt ℂ) : PureDim (U.pt s) d :=
  have := h.smooth
  fun x => h.dim _ ▸ U.π.hasDim_an x

lemma range_an_support [IsClosedImmersion i.hom] (s : S.pt ℂ) :
    range (i.an s) = X.anSet s i.hom.ker.support := by
  rw [i.range_an, Scheme.Hom.support_ker, i.hom.isClosedMap.isClosed_range.closure_eq]

lemma mem_range_an_of_cuts [IsClosedImmersion i.hom] {ι : Type*}
    {z : ι → X.X.Raw} {V : Set X.X} (hz : i.hom.ker.CutsOn z V)
    {x : X.pt s} (hx : x ∈ X.anSet s V) :
    x ∈ range (i.an s) ↔ (fun m => x.1.eval (z m)) = 0 := by
  rw [range_an_support, mem_anSet]
  change _ ∈ i.hom.ker.support ↔ _
  rw [Scheme.IdealSheafData.mem_support_iff_stalk_le, hz.cuts _ hx, Ideal.span_le,
    range_subset_iff, funext_iff]
  exact forall_congr' fun _ => (Scheme.pt.eval_eq_zero_iff ..).symm

lemma ThomPair.exists_chart (h : ThomPair i j d)
    {z : Fin d → X.X.Raw} {V : X.X.Opens} (hz : i.hom.ker.CutsOn z V)
    {x : X.pt s} (hx : x ∈ range (i.an s)) (hxv : x ∈ X.anSet s V) :
    ∃ (n : ℕ) (e : Chart (X.pt s) ((Fin d → ℂ) × Cn n)), x ∈ e.source ∧
      (∀ y, (e y).1 = fun m => y.1.eval (z m)) ∧
      ∀ᶠ y in 𝓝 x, y ∈ range (i.an s) ↔ (e y).1 = 0 := by
  have := h.closed
  obtain ⟨n, e, he, he'⟩ :=
    (show X.π.Coord x.1.support (fun m => z m x.1.support) from by
      obtain ⟨p, rfl⟩ := hx; exact h.coord hz _ hxv).exists_anChart (x := x) z
        (fun m => hz.reg m _ hxv)

  refine ⟨n, e, he, fun y => funext (he' y), ?_⟩
  filter_upwards [(isOpen_anSet s V.isOpen).mem_nhds hxv] with y hy
  rw [mem_range_an_of_cuts hz hy, funext (he' y)]

lemma ThomPair.exists_normal_chart (h : ThomPair i j d)
    {x : X.pt s} (hx : x ∈ range (i.an s)) :
    ∃ (n : ℕ) (e : Chart (X.pt s) ((Fin d → ℂ) × Cn n)), x ∈ e.source ∧
      ∀ᶠ y in 𝓝 x, y ∈ range (i.an s) ↔ (e y).1 = 0 := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨V, z, hp, hz⟩ := h.exists_eqns p.1.support
  obtain ⟨n, e, he, -, he'⟩ := h.exists_chart hz (mem_range_self _) hp
  exact ⟨n, e, he, he'⟩

variable {Y E F : SFT T} {k : E ⟶ Y} {l : F ⟶ Y} {t : T.pt ℂ}

lemma preimage_range_an_of_pullback [IsClosedImmersion k.hom]
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} (sq : IsPullback i.hom g f k.hom)
    {u : X.pt s → Y.pt t} (hu : ∀ x, (u x).1 = f.pt x.1) :
    u ⁻¹' range (k.an t) = range (i.an s) := by
  have : IsClosedImmersion i.hom := MorphismProperty.of_isPullback sq.flip inferInstance
  rw [Hom.range_an, Hom.range_an, range_cart_sq sq]
  ext x
  rw [mem_preimage, mem_anSet, hu, Scheme.pt.support_pt]
  rfl

/-- Analytic simultaneous normal charts under Cartesian pullback. -/
lemma ThomPair.exists_common_normal_chart (h : ThomPair i j d) (h' : ThomPair k l d)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} (sq : IsPullback i.hom g f k.hom)
    {u : X.pt s → Y.pt t} (hu : ∀ x, (u x).1 = f.pt x.1)
    {x : X.pt s} (hx : x ∈ range (i.an s)) :
    ∃ (n n' : ℕ) (e : Chart (X.pt s) ((Fin d → ℂ) × Cn n))
        (e' : Chart (Y.pt t) ((Fin d → ℂ) × Cn n')),
      x ∈ e.source ∧ u x ∈ e'.source ∧
      (∀ᶠ y in 𝓝 x, y ∈ range (i.an s) ↔ (e y).1 = 0) ∧
      (∀ᶠ y in 𝓝 (u x), y ∈ range (k.an t) ↔ (e' y).1 = 0) ∧
      (∀ y, (e y).1 = (e' (u y)).1) := by
  have := h'.closed
  have hx' : u x ∈ range (k.an t) := (preimage_range_an_of_pullback sq hu).ge hx
  obtain ⟨p, hp⟩ := hx'
  obtain ⟨V, z, hv, hz⟩ := h'.exists_eqns p.1.support
  have hv' : u x ∈ Y.anSet t V := hp ▸ (show k.an t p ∈ Y.anSet t V from hv)
  have hv'' : x ∈ X.anSet s (f ⁻¹ᵁ V) := by
    rw [mem_anSet, hu] at hv'; exact hv'
  obtain ⟨n', e', he', ee', ce'⟩ := h'.exists_chart hz ⟨p, hp⟩ hv'
  obtain ⟨n, e, he, ee, ce⟩ := h.exists_chart (V := f ⁻¹ᵁ V) (hz.pullback sq) hx hv''
  refine ⟨n, n', e, e', he, he', ce, ce', fun y => ?_⟩
  rw [ee, ee', hu]
  exact funext fun m => (Scheme.pt.eval_pt ..).symm

end AlgebraicGeometry.SFT
