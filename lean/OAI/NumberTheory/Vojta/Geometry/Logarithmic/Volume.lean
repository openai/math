module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LogCotangent
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison

/-! # Volumes of coordinate tuples -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

/-- Smooth of relative dimension n. -/
structure SmoothN (f : X ⟶ S) (n : ℕ) : Prop where
  smooth : Smooth f
  rdim : ∀ x, f.rdim x = n

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma cot (h : SmoothN f n) : (cotangent f).VBOfRank n :=
  have := h.smooth
  cotangent.vb h.rdim

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

def volume (h : SmoothN f n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.cot.volume x (cotangent.dx f x ∘ z)

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

def jacobian (h : SmoothN f n) (k : SmoothN g n) (w : p ≫ f = g) : Y.Raw :=
  (cotangent.mapOver w).jacobian h.cot k.cot

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

/-- SNC and smooth of relative dimension n. -/
structure SNCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  snc : SNC f D
  dim : SmoothN f n

namespace SNCN

open logCotangent

variable {f : X ⟶ Sp K} {D : Set X}

lemma logCot (h : SNCN f D n) : (logCotangent f D).VBOfRank n :=
  vb h.snc h.dim.rdim

def volume (h : SNCN f D n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.logCot.volume x (dx f D x ∘ z)

def sectionIncl (h : SNCN f D n) : X.Raw :=
  (inclusion f D).jacobian h.dim.cot h.logCot

variable (h : SNCN f D n)

lemma volume_incl (x : X) (z : Fin n → X.Os x) :
    h.volume x z = h.sectionIncl x * h.dim.volume x z := by
  refine Eq.trans ?_ (((inclusion f D).volume_comp h.dim.cot h.logCot x
    (cotangent.dx f x ∘ z)).trans (congrArg (h.sectionIncl x * ·)
      (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) (h.dim.volume x z))))
  exact congrArg (h.logCot.volume x) (funext fun i => (inclusion_dx f D x (z i)).symm)

lemma volume_dlog (x : X) (m : Fin n → MonoidAt D x) :
    h.volume x (α D x ∘ m) =
      (∏ i, α D x (m i)) * h.logCot.volume x (dlog f D x ∘ m) :=
  (congrArg (h.logCot.volume x) (funext fun i => dx_α f D (m i))).trans
    ((h.logCot.volume x).map_smul_univ (α D x ∘ m) (dlog f D x ∘ m))

lemma volume_chart {x : X} {z : Fin n → X.Os x} (c : IsLogChart f D x z) :
    Associated (boundarySection D x) (h.volume x z) := by
  refine (c.associated h.snc.nc.isCartier).trans ?_
  obtain ⟨m, _, e⟩ := c.freeGenerators h.snc.nc
  obtain rfl : z = α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := exists_basis h.snc.nc m c
  rw [h.volume_dlog]
  exact associated_mul_unit_right _ _ ((h.logCot.isUnit_volume_iff _).mpr ⟨b, funext hb⟩)

lemma associated_sectionIncl (x : X) : Associated (boundarySection D x) (h.sectionIncl x) := by
  obtain ⟨z, c⟩ := h.snc.exists_logChart x (h.dim.rdim x)
  refine (h.volume_chart c).trans ?_
  rw [h.volume_incl]
  exact (associated_mul_unit_right _ _ (h.dim.volume_chart c.chart)).symm

lemma associated_volume (x : X) (z : Fin n → X.Os x) :
    Associated (boundarySection D x * h.dim.volume x z) (h.volume x z) := by
  rw [h.volume_incl]
  exact (h.associated_sectionIncl x).mul_right _

lemma cuts : Cuts (boundaryIdeal D)
    ((logCotangent f D).detLine / canonical f) h.sectionIncl where
  reg := by
    have := (inclusion f D).reg_jacobian h.dim.cot h.logCot
    rw [Scheme.Hom.id_lineMap] at this
    exact this
  stalk x := by
    rw [(cuts_boundary h.snc.nc.isCartier).stalk, le_antisymm_iff,
      Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
    exact (h.associated_sectionIncl x).symm.dvd_dvd

lemma logCanonical_iso (h : SNCN f D n) :
    (logCanonical f D).Isomorphic (logCotangent f D).detLine := by
  have hc := h.snc.nc.isCartier
  refine ((LineBundle.Isomorphic.refl _).mul
    ((cuts_boundary hc).isomorphic h.cuts hc)).trans ?_
  rw [mul_div_cancel]

variable {g : Y ⟶ Sp K} {E : Set Y}

lemma volume_pull (k : SNCN g E n) (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = (mapOver w s).jacobian h.logCot k.logCot y *
      p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, ← (mapOver w s).volume_comp]
  exact congrArg (k.logCot.volume y) (funext fun i => (mapOver_dx w s y (z i)).symm)

lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ z) := by
  refine dvd_trans ?_ (k.associated_volume _ _).symm.dvd
  rw [h.volume_pull k w s]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_trans (dvd_mul_right _ _)
    (h.associated_volume _ _).dvd)) _

end SNCN

lemma SNC.logCanonical_iso {f : X ⟶ Sp K} {D : Set X} (h : SNC f D) (hf : ConstRdim f) :
    (logCanonical f D).Isomorphic (logCotangent f D).detLine :=
  have ⟨_, e⟩ := hf
  SNCN.logCanonical_iso ⟨h, h.smooth, e⟩

end OAI.NumberTheory.Vojta.Geometry
