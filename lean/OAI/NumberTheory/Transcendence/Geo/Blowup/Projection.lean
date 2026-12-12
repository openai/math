module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Blowup.AffineSpace

/-! # Projection to projective space from a blowup

When a family of sections generates an ideal that becomes effective Cartier,
the corresponding map to projective space exists on the blowup.

* `PSpace.Incidence`: cross-relations for sections (not necessarily generating)
* `IsBlowup.exists_incidence`
* `IsBlowup.originProjection` blowing up the origin of affine space
-/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {T T' : Scheme.{0}} {ι : Type}

namespace PSpace

/-- Incidence equations. -/
def Incidence (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∀ i j, s i * f.rawMap (X j) = s j * f.rawMap (X i)

variable {f g : T ⟶ PSpace ι} {s t : ι → T.Raw}

lemma HasCoords.incidence (h : HasCoords f s) : Incidence f s :=
  h.cross (hasCoords_pull_X f)

namespace Incidence

lemma scale (h : Incidence f s) (a : T.Raw) :
    Incidence f (fun i ↦ a * s i) := fun i j ↦ by
  rw [mul_assoc, mul_assoc, h]

lemma comp (h : Incidence f s) (p : T' ⟶ T) :
    Incidence (p ≫ f) (fun i ↦ p.rawMap (s i)) := fun i j ↦ by
  rw [Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    ← map_mul, h]

lemma of_scale {a : T.Raw} (h : Incidence f s)
    (hr : ∀ x, a x ∈ (T.Os x)⁰) (e : ∀ i, a * t i = s i) :
    Incidence f t := by
  intro i j
  have hs := h i j
  rw [← e, ← e, mul_assoc, mul_assoc] at hs
  exact funext fun x ↦ (mul_cancel_left_mem_nonZeroDivisors (hr x)).mp (congrFun hs x)

lemma hasCoords (h : Incidence f s) (hu : ∀ x : T, ∃ i, IsUnit (s i x)) :
    HasCoords f s :=
  (hasCoords_pull_X f).of_cross hu fun i j ↦ by
    rw [mul_comm, h, mul_comm]

lemma exists_scale (h : Incidence f s) :
    ∃ a, ∀ i, a * f.rawMap (X i) = s i := by
  have ex (x : T) : ∃ b, ∀ i, b * f.rawMap (X i) x = s i x := by
    obtain ⟨j,hj⟩ := (hasCoords_pull_X f).exists_isUnit x
    obtain ⟨b,eb⟩ := show _ ∣ s j x from hj.dvd
    refine ⟨b, fun i ↦ hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ← eb, mul_comm _ (s i x)]
    exact congrFun (h j i) x
  choose a ea using ex
  exact ⟨a, fun i ↦ funext fun x ↦ ea x i⟩

lemma mul_germ_ratio (h : Incidence f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  obtain ⟨a,ea⟩ := h.exists_scale
  rw [← ea, ← ea, Pi.mul_apply, Pi.mul_apply, mul_assoc,
    (hasCoords_pull_X f).mul_germ_ratio]

private lemma span_eq {a : T.Raw} (ea : ∀ i, a * f.rawMap (X i) = s i) (x : T) :
    Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {a x} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← ea]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · obtain ⟨i,hi⟩ := (hasCoords_pull_X f).exists_isUnit x
    rw [← Ideal.span_singleton_mul_right_unit hi (a x)]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨i,(congrFun (ea i) x).symm⟩)

lemma mem_chart (h : Incidence f s) (i : ι) (x : T)
    (hc : PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f x ∈ chart i ↔ Ideal.span (Set.range fun j ↦ s j x) ≤ Ideal.span {s i x} := by
  obtain ⟨a,ea⟩ := h.exists_scale
  rw [span_eq ea, ← ea i, Pi.mul_apply, span_le_mul_iff (hc.of_le_span (span_eq ea x).le)]
  exact (hasCoords_pull_X f).mem_chart ..

lemma unique (h : Incidence f s) (h' : Incidence g s)
    (hc : ∀ x, PrincipalCartier (Ideal.span (Set.range fun j ↦ s j x))) :
    f = g := by
  obtain ⟨a,ea⟩ := h.exists_scale
  exact (hasCoords_pull_X f).unique
    ((h'.of_scale (fun x ↦ (hc x).of_le_span (span_eq ea x).le) ea).hasCoords
      (hasCoords_pull_X f).exists_isUnit)

end Incidence

lemma generates_of_span {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (h : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    ∃ t : ι → T.Raw, M.Generates t ∧ ∀ i, e * t i = s i := by
  have hd (i x) : e x ∣ s i x :=
    Ideal.mem_span_singleton.mp ((h x).le (Ideal.subset_span ⟨i,rfl⟩))
  choose t ht using hd
  have eq (i) : e * t i = s i := funext fun x ↦ (ht i x).symm
  refine ⟨t,⟨fun i ↦ he.div hr (by rw [eq]; exact hs i), fun x ↦ ?_⟩,eq⟩
  have pc : PrincipalCartier (Ideal.span {e x}) := ⟨_,hr x,rfl⟩
  obtain ⟨i,hi⟩ := pc.le_of_iSup (fun i ↦ Ideal.span {s i x})
    (by simpa only [Ideal.span_range_eq_iSup] using h x)
  rw [ht i x] at hi
  exact ⟨i,(span_le_mul_iff (hr x)).mp hi⟩

lemma exists_incidence {L : T.Line} {I : T.IdealSheafData}
    (hc : I.IsCartier) (hs : ∀ i, L.Reg (s i))
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! f, Incidence f s := by
  obtain ⟨N,e,he,ee⟩ := hc.exists_line
  obtain ⟨t,ht,et⟩ := generates_of_span (M := N⁻¹ * L) he
    (fun x ↦ (hc.principal x).of_le_span (ee x).le) (by rwa [mul_inv_cancel_left])
    (fun x ↦ (h x).symm.trans (ee x))
  have hi : Incidence ht.hom s := by rw [← funext et]; exact ht.hasCoords.incidence.scale e
  exact ⟨_,hi,fun _ hg ↦ (hi.unique hg (fun x ↦ (h x) ▸ hc.principal x)).symm⟩

lemma Incidence.lineMap_isomorphic (h : Incidence f s)
    {L M : T.Line} {e : T.Raw} (he : L.Reg e)
    (hr : ∀ x, e x ∈ (T.Os x)⁰)
    (hs : ∀ i, (L * M).Reg (s i))
    (heq : ∀ x, Ideal.span (Set.range fun i ↦ s i x) = Ideal.span {e x}) :
    (f.lineMap (O1 ι)).Isomorphic M := by
  obtain ⟨t,ht,et⟩ := generates_of_span he hr hs heq
  exact ((h.of_scale hr et).hasCoords ht.exists_isUnit).lineMap_isomorphic ht.reg

end PSpace

namespace Scheme.IdealSheafData

lemma stalk_comap_span {I : T.IdealSheafData} {s : ι → T.Raw}
    (h : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x))
    (p : T' ⟶ T) (y : T') :
    (I.comap p).stalk y = Ideal.span (Set.range fun i ↦ p.rawMap (s i) y) := by
  rw [stalk_comap, h, Ideal.map_span, ← Set.range_comp]
  rfl

namespace IsBlowup

variable {p : T' ⟶ T} {I : T.IdealSheafData} {s : ι → T.Raw}

lemma exists_incidence (h : I.IsBlowup p) {L : T.Line}
    (hs : ∀ i, L.Reg (s i)) (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) :
    ∃! g, PSpace.Incidence g (fun i ↦ p.rawMap (s i)) :=
  PSpace.exists_incidence h.isCartier (fun i ↦ (hs i).pull p) (stalk_comap_span he p)

lemma mem_chart_of_incidence (h : I.IsBlowup p) {g : T' ⟶ PSpace ι}
    (hg : PSpace.Incidence g (fun i ↦ p.rawMap (s i)))
    (he : ∀ x, I.stalk x = Ideal.span (Set.range fun i ↦ s i x)) (i : ι) (y : T') :
    g y ∈ PSpace.chart i ↔
      (I.comap p).stalk y ≤ Ideal.span {p.rawMap (s i) y} := by
  rw [stalk_comap_span he]
  exact hg.mem_chart i y ((stalk_comap_span he p y) ▸ h.isCartier.principal y)

open AffineSpace

variable {S Y : Scheme.{0}} {q : Y ⟶ 𝔸(ι; S)}
  (h : (originIdeal S ι).IsBlowup q)

include h in
lemma exists_origin_incidence : ∃! g, PSpace.Incidence g (fun i ↦ q.rawMap (raw S i)) :=
  h.exists_incidence (L := 1) (fun _ x ↦ (regAt_raw _ x).line) (stalk_originIdeal S ι)

/-- Projection from the blowup of the origin of affine space. -/
def originProjection : Y ⟶ PSpace ι :=
  h.exists_origin_incidence.exists.choose

lemma originProjection_incidence :
    PSpace.Incidence h.originProjection (fun i ↦ q.rawMap (raw S i)) :=
  h.exists_origin_incidence.exists.choose_spec

lemma originProjection_mem_chart [Finite ι] (i : ι) (y : Y) :
    h.originProjection y ∈ PSpace.chart i ↔ y ∈ Set.range (h.affineSpaceChart i trivial) := by
  erw [mem_range_affineSpaceChart]
  exact h.mem_chart_of_incidence h.originProjection_incidence (stalk_originIdeal S ι) i y

set_option backward.isDefEq.respectTransparency false in
lemma hasCoords_affineSpaceChart [Finite ι] [DecidableEq ι] (i : ι) :
    PSpace.HasCoords (h.affineSpaceChart i trivial ≫ h.originProjection)
      (fun j ↦ if j = i then 1 else raw S j) := by
  have hc := h.originProjection_incidence.comp (h.affineSpaceChart i trivial)
  simp only [← RingHom.comp_apply, ← Hom.comp_rawMap,
    affineSpaceChart_fac, blow_rawMap] at hc
  refine (hc.of_scale (a := raw S i)
    (fun x ↦ (AffineSpace.chart x).coord.mem_nonZeroDivisors i) ?_).hasCoords
      (fun x ↦ ⟨i,by simp⟩)
  intro j
  rcases eq_or_ne j i with rfl | ne
  · erw [ite_eq_left rfl, mul_one, blowCoords_self]
  · erw [ite_eq_right ne, blowCoords_mem _ _ _ (Set.mem_univ j) ne]

end IsBlowup

end Scheme.IdealSheafData

end AlgebraicGeometry
