module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Log.SpDivisors
public import OAI.NumberTheory.Transcendence.Geo.Log.Dx
public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn

/-!
# A log differential on the affine line

For a simple divisor defined by `d`, a canonical generator `dt/d`.
We characterize it by two identities: multiplying it by d and by d'
gives dt and dlog d respectively. This also gives naturality under any
map of coefficient rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Polynomial

lemma LogFam.hasDeriv_iff {S T : LogSch} {p : S ⟶ T} {w : p.OneForm}
    {r r' : S.X.𝒪.Sections} :
    HasDeriv p w r r' ↔ p.family.diff.dx r = r' • w :=
  ⟨fun h => by ext x; exact h x,
   fun h x => congrArg (fun v => v x ()) h⟩

namespace LogSch

open LogFam

variable {R : Type} [CommRing R]

lemma spScalars_apply (r : R) (x : Sp R) (u : Unit) :
    spScalars R r x u = Sp.raw r x := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  rfl

variable (d : R[X])

abbrev polyIdeal := Sp.ideal (Ideal.span {d})

abbrev polyLine := ofOne (polyIdeal d)

abbrev polyProjection : polyLine d ⟶ units (Sp R) := toUnits _ (Sp.map C)

def polyLog : (polyLine d).log.Sections :=
  spGeneratorSec (fun _ : Unit => d) ()

local notation "P" => polyProjection d
local notation "δ" => LogFam.diff (Hom.family P)
abbrev polyScalars : R[X] →+* (polyLine d).X.𝒪.Sections := spScalars R[X]

local notation "σ" => polyScalars d

lemma polyLog_α :
    ((polyLine d).log.over _).α (polyLog d) = σ d := by
  ext x
  exact (spScalars_apply ..).symm

lemma hasDeriv_poly_C (w : (P).OneForm) (r : R) :
    HasDeriv (P) w (σ (C r)) 0 := by
  rw [← (P).mapSec_spScalars C
    ((Category.comp_id (Sp.map C)).trans (Category.id_comp _).symm)]
  exact HasDeriv.constBase _

lemma dx_poly (q : R[X]) :
    (δ).dx (σ q) = σ (derivative q) • (δ).dx (σ Polynomial.X) := by
  rw [← hasDeriv_iff]
  simpa only [mul_one] using HasDeriv.polynomial (p := P)
    (w := (δ).dx (σ Polynomial.X)) (x' := 1) σ (hasDeriv_poly_C d _)
    (by rw [hasDeriv_iff, one_smul]) q

def IsPolyForm (w : (P).OneForm) : Prop :=
  σ d • w = (δ).dx (σ Polynomial.X) ∧ σ (derivative d) • w = (δ).dlog (polyLog d)

lemma exists_polyForm (hd : d.Separable) : ∃ w, IsPolyForm d w := by
  have h := (δ).dx_α (polyLog d)
  rw [polyLog_α, dx_poly] at h
  obtain ⟨a, b, e⟩ := hd
  refine ⟨σ a • ((δ).dx (σ Polynomial.X) : (P).OneForm) +
    σ b • ((δ).dlog (polyLog d) : (P).OneForm), ?_, ?_⟩
  · rw [smul_add, smul_comm, smul_comm _ (σ b), ← h, ← mul_smul, ← mul_smul,
      ← map_mul, ← map_mul, ← add_smul, ← map_add, e, map_one, one_smul]
  · rw [smul_add, smul_comm, smul_comm _ (σ b), h, ← mul_smul, ← mul_smul,
      ← map_mul, ← map_mul, ← add_smul, ← map_add, e, map_one, one_smul]

open Classical in
def polyForm : (P).OneForm :=
  if hd : d.Separable then (exists_polyForm d hd).choose else 0

lemma polyForm_spec (hd : d.Separable) : IsPolyForm d (polyForm d) := by
  rw [polyForm, dite_eq_left hd]
  exact (exists_polyForm d hd).choose_spec

lemma hasDeriv_X (hd : d.Separable) :
    HasDeriv P (polyForm d) (σ Polynomial.X) (σ d) :=
  hasDeriv_iff.mpr (polyForm_spec d hd).1.symm

lemma hasDeriv_poly (hd : d.Separable) (q : R[X]) :
    HasDeriv P (polyForm d) (σ q) (σ (derivative q * d)) :=
  HasDeriv.polynomial_mul _ _ (hasDeriv_poly_C d _) (hasDeriv_X d hd) _

lemma polyForm_dlog (hd : d.Separable) :
    σ (derivative d) • polyForm d = (δ).dlog (polyLog d) :=
  (polyForm_spec d hd).2

lemma polyForm_unique (hd : d.Separable) {w} (h : IsPolyForm d w) :
    w = polyForm d := by
  have h' := polyForm_spec d hd
  obtain ⟨a,b,e⟩ := hd
  have ep := congrArg σ e
  rw [map_add, map_mul, map_mul, map_one] at ep
  rw [← one_smul (polyLine d).X.𝒪.Sections w, ← ep, add_smul, mul_smul, mul_smul,
    h.1, h.2, ← h'.1, ← h'.2, ← mul_smul, ← mul_smul, ← add_smul, ep, one_smul]

variable {S : Type} [CommRing S] {d} {e : S[X]}
variable (f : R →+* S) {u : polyLine e ⟶ polyLine d}
variable (hu : u.hom = Sp.map (mapRingHom f))

include hu

lemma polySquare :
    u ≫ polyProjection d = polyProjection e ≫ unitsMap (Sp.map f) := by
  apply toUnits_ext
  simp only [comp_hom, hu, polyProjection, toUnits_hom, unitsMap_hom, ← Sp.map_comp]
  congr 1
  ext
  simp

lemma polyLine_sec (q : R[X]) :
    u.hom.map𝒪.sections (σ q) = spScalars S[X] (q.map f) :=
  Hom.mapSec_spScalars u (mapRingHom f) (f := 𝟙 _) (g := 𝟙 _) (by
    rw [Category.comp_id, Category.id_comp, hu]) q

lemma polyLog_map (he : d.map f = e) :
    u.log.sections.map (polyLog d) = polyLog e := by
  have H : (polyLine e).log.sections.α (u.log.sections.map (polyLog d)) =
      (polyLine e).log.sections.α (polyLog e) := by
    rw [u.log.sections.comm, polyLog_α, polyLog_α, polyLine_sec f hu, he]
  ext p
  exact (ofDivisors_injective (fun _ : Unit => polyIdeal e) p)
    (congrArg (fun s => s p ()) H)

lemma polyForm_map (hd : d.Separable) (he : d.map f = e) :
    (allows_square (polySquare f hu)).omegaMap.sections (polyForm d) = polyForm e := by
  let A := allows_square (polySquare f hu)
  apply polyForm_unique e (he ▸ hd.map)
  constructor
  · have h := congrArg A.omegaMap.sections (polyForm_spec d hd).1
    rwa [LinearMap.map_smulₛₗ, A.sections_dx, polyLine_sec f hu, polyLine_sec f hu,
      he, map_X] at h
  · have h := congrArg A.omegaMap.sections (polyForm_spec d hd).2
    rwa [LinearMap.map_smulₛₗ, A.sections_dlog, polyLine_sec f hu,
      ← derivative_map, he, polyLog_map f hu he] at h

end LogSch
end OAI.NumberTheory.Transcendence
