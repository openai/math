module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-!
# Homogeneous equations

Closed subschemes in (finite) projective space over an affine base
are defined by homogeneous equations. Main statements:

* `lift_iff` for schemes `V`;
* `Rep.mem_range_iff` for ring points with coords.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

variable {T V : Scheme.{0}} {ι R A : Type} [CommRing R] [CommRing A]

local notation "P" => Sp R ⨯ PSpace ι

/-- The homogeneous equations vanishing on T. -/
def polys (f : T ⟶ P) : Set (MvPolynomial ι R) :=
  {p | (∃ d, p.IsHomogeneous d) ∧ f.rawMap (poly p) = 0}

variable (f : T ⟶ Sp R ⨯ PSpace ι) {p : MvPolynomial ι R} {d : ℕ}

/-- Vanishing at a stalk, written on a chart. -/
theorem rawMap_poly_eq_zero_iff (hp : p.IsHomogeneous d)
    (i : ι) (x : T) (hx : f x ∈ relChart (Sp R) i) :
    f.rawMap (poly p) x = 0 ↔
      f.mapOs x ((P).germOs _ (f x) hx (chartPoly i p)) = 0 := by
  rw [Scheme.Hom.rawMap_apply, poly_eq i hp _ hx, map_mul]
  exact (IsUnit.map _ (((isUnit_relX _ _ _).mpr hx).pow d)).mul_right_eq_zero

/-- Any chart equation can be homogenized to vanish globally. -/
theorem exists_polys_of_app_eq_zero [CompactSpace T] [QuasiSeparatedSpace T]
    (i : ι) (s : Γ(P, relChart (Sp R) i)) (hs : f.app _ s = 0) :
    ∃ q ∈ polys f, chartPoly i q = s := by
  obtain ⟨d, p, hp, rfl⟩ := exists_chartPoly i s
  have hw := reg_relX (Sp R) i
  obtain ⟨n, hn⟩ := (hw.pull f).kill ((reg_poly hp).pull f) (by
    rw [← hw.preimage_unitOpen, unitOpen_relX]
    intro x hx
    erw [rawMap_poly_eq_zero_iff f hp i x hx, f.mapOs_germOs, hs, map_zero])
  refine ⟨(MvPolynomial.X i)^n * p, ⟨⟨_, (MvPolynomial.isHomogeneous_X_pow i n).mul hp⟩, ?_⟩, ?_⟩
  · simpa only [map_mul, map_pow, poly_X] using hn
  · simp only [map_mul, map_pow, chartPoly_X, relRatio_self, one_pow, one_mul]

theorem ker_le_of_polys [CompactSpace T] [QuasiSeparatedSpace T]
    (g : V ⟶ P) (h : ∀ q ∈ polys f, g.rawMap (poly q) = 0) :
    f.ker ≤ g.ker := by
  refine (g.le_ker_iff_stalk _).mpr fun x => ?_
  obtain ⟨i, hx⟩ := exists_mem_relChart _ (g x)
  let U : (P).affineOpens := ⟨_, isAffineOpen_relChart (Sp R) i⟩
  rw [← f.ker.map_germOs_ideal U _ hx, Ideal.map_le_iff_le_comap]
  intro s hs
  obtain ⟨q, hq, rfl⟩ := exists_polys_of_app_eq_zero f i s
    (RingHom.mem_ker.mp (f.ideal_ker_le U hs))
  obtain ⟨d, hd⟩ := hq.1
  exact (rawMap_poly_eq_zero_iff g hd i x hx).mp (congrFun (h q hq) x)

/-- Equations characterize lifting through a closed immersion. -/
theorem lift_iff [Finite ι] [IsClosedImmersion f] (g : V ⟶ P) :
    (∃ a : V ⟶ T, a ≫ f = g) ↔
      ∀ q ∈ polys f, g.rawMap (poly q) = 0 := by
  constructor
  · rintro ⟨_, rfl⟩ q hq
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, hq.2, map_zero]
  · intro h
    have := (quasiCompact_iff_compactSpace (f ≫ prod.fst)).mp inferInstance
    have := quasiSeparatedSpace_of_quasiSeparated (f ≫ prod.fst)
    exact ⟨_, IsClosedImmersion.lift_fac f g (ker_le_of_polys f g h)⟩

theorem HasCoords.lift_iff [Finite ι] [IsClosedImmersion f]
    (g : V ⟶ Sp R) {k : V ⟶ PSpace ι} {s} (h : HasCoords k s) :
    (∃ a : V ⟶ T, a ≫ f = prod.lift g k) ↔
      ∀ q ∈ polys f, g.polyRaw s q = 0 := by
  rw [PSpace.lift_iff]
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  obtain ⟨d, hd⟩ := hq.1
  rw [h.polyRaw_eq g hd, (h.unit.isUnit.pow d).mul_right_eq_zero]

theorem HasCoords.mem_polys_iff {k : T ⟶ PSpace ι} {s}
    (h : HasCoords k s) (g : T ⟶ Sp R) :
    p ∈ polys (prod.lift g k) ↔
      (∃ d, p.IsHomogeneous d) ∧ g.polyRaw s p = 0 := by
  refine and_congr_right fun ⟨d, hd⟩ => ?_
  rw [h.polyRaw_eq g hd, (h.unit.isUnit.pow d).mul_right_eq_zero]

open MvPolynomial

theorem pt_polyRaw (x : (Sp R).pt A) (v : ι → A) (q : MvPolynomial ι R) :
    x.hom.polyRaw (fun i => Sp.raw (v i)) q =
      Sp.raw (eval₂Hom x.toRingHom v q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp
    obtain ⟨g, rfl⟩ := Sp.ptEquiv.symm.surjective x
    change (Sp.pt g).hom.spCoord a = Sp.raw ((Sp.pt g).toRingHom a)
    simpa [Scheme.Hom.spCoord_def, Sp.hom_pt] using
      Scheme.Hom.spCoord_comp_map (𝟙 (Sp A)) g a
  | add => simp [*]
  | mul_X => simp [*]

local notation "π" => (prod.fst : P ⟶ _)
local notation "σ" => (prod.snd : P ⟶ _)

/-- Test vanishing at a point via representative coordinates. -/
theorem Rep.rawMap_poly_eq_zero_iff {x : (P).pt A} {v}
    (h : Rep ((σ).pt x) v) (hp : p.IsHomogeneous d) :
    x.hom.rawMap (poly p) = 0 ↔
      eval₂Hom ((π).pt x).toRingHom v p = 0 := by
  rw [← map_eq_zero_iff (Sp.raw (R := A)) Sp.raw_injective, ← pt_polyRaw,
    h.hasCoords.polyRaw_eq _ hp, (h.hasCoords.unit.isUnit.pow d).mul_right_eq_zero]
  rw [show prod.lift ((π).pt x).hom ((σ).pt x).hom = x.hom from
    prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _)]

/-- Equations characterize the points of a closed subscheme. -/
theorem Rep.mem_range_iff [Finite ι] [IsClosedImmersion f] {x : (P).pt A} {v}
    (h : Rep ((σ).pt x) v) :
    x ∈ Set.range f.pt ↔ ∀ q ∈ polys f, eval₂Hom ((π).pt x).toRingHom v q = 0 := by
  refine Iff.trans ?_ ((lift_iff f x.hom).trans ?_)
  · exact ⟨fun ⟨y, hy⟩ => ⟨y.hom, congrArg Scheme.pt.hom hy⟩,
      fun ⟨a, ha⟩ => ⟨⟨a⟩, Scheme.pt.ext ha⟩⟩
  · exact forall_congr' fun q => forall_congr' fun hq => h.rawMap_poly_eq_zero_iff hq.1.choose_spec

theorem Rep.exists_lift_iff [Finite ι]
    (g : T ⟶ Sp R) (k : T ⟶ PSpace ι) [IsClosedImmersion (prod.lift g k)]
    (x : (Sp R).pt A) {y : (PSpace ι).pt A} {v} (h : Rep y v) :
    (∃ z : T.pt A, g.pt z = x ∧ k.pt z = y) ↔
      ∀ q ∈ polys (prod.lift g k), eval₂Hom x.toRingHom v q = 0 := by
  refine Iff.trans ?_ ((h.hasCoords.lift_iff (prod.lift g k) x.hom).trans ?_)
  · constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨_, prod.comp_lift z.hom g k⟩
    · rintro ⟨a, ha⟩
      refine ⟨⟨a⟩, Scheme.pt.ext ?_, Scheme.pt.ext ?_⟩
      · change a ≫ g = _
        rw [← prod.lift_fst g k, ← Category.assoc, ha, prod.lift_fst]
      · change a ≫ k = _
        rw [← prod.lift_snd g k, ← Category.assoc, ha, prod.lift_snd]
  · simp only [pt_polyRaw, map_eq_zero_iff Sp.raw Sp.raw_injective]

end AlgebraicGeometry.PSpace
