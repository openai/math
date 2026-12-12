module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts

/-!
# Integral beacon models after scaling: API

Relative version of `One/M/Mark/RescaleSpec`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open MumfordTate.M AlgebraicGeometry CategoryTheory Polynomial

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- With a map of coefficients, substitute `c * X` for `X`. -/
def scale (φ : R →+* S) (c : S) : R[X] →+* S[X] :=
  eval₂RingHom (C.comp φ) (C c * X)

@[simp]
lemma scale_C (φ : R →+* S) (c : S) (a : R) :
    scale φ c (C a) = C (φ a) := by simp [scale]

@[simp]
lemma scale_X (φ : R →+* S) (c : S) :
    scale φ c X = C c * X := by simp [scale]

lemma dvd_scale (φ : R →+* S) (c : S) : X ∣ scale φ c X := by
  rw [scale_X]
  exact dvd_mul_left ..

lemma scale_comp (ψ : S →+* T) (d : T) (φ : R →+* S) (c : S) :
    (scale ψ d).comp (scale φ c) = scale (ψ.comp φ) (ψ c * d) := by
  ext <;> simp [mul_assoc]

lemma scale_one (φ : R →+* S) :
    scale φ 1 = mapRingHom φ := by
  ext <;> simp

variable {α : Type} {F : Cube α ⥤ SFT (Sp S[X])} {r : ℕ}

/-- Separation of beacon faces witnessed via projective space over ℤ. -/
def Toric (b : Beacon F r) : Prop :=
  ∃ (z : (F.obj Cube.empty).X ⟶ PSpace (Fin (r+2)))
    (w : Fin (r+2) → Set (PSpace (Fin (r+2)))),
    (∀ i, IsClosed (w i)) ∧ (∀ x, ∃ i, x ∉ w i) ∧
    ∀ i, b.face i = (z : _ → _) ⁻¹' w i

/-- A beacon comes from a projective beacon over R by base change. -/
def HasModel (b : Beacon F r) (f : R[X] →+* S[X]) : Prop :=
  ∃ (G : Cube α ⥤ SFT (Sp R[X]))
    (a : SFT.CartNat (Sp.map f) F G)
    (c : Beacon G r) (hf : X ∣ f X),
    (∀ i, IsProjective (G.obj i).π) ∧ c.baseChange a hf = b

variable {b : Beacon F r}

lemma Toric.baseChange (hb : Toric b)
    {F' : Cube α ⥤ SFT (Sp T[X])} {g : S[X] →+* T[X]}
    (a : SFT.CartNat (Sp.map g) F' F) (hg : X ∣ g X) :
    Toric (b.baseChange a hg) := by
  obtain ⟨z,w,hc,hs,hf⟩ := hb
  refine ⟨(a.app _).hom ≫ z, w, hc, hs, fun i => ?_⟩
  rw [Beacon.baseChange_face, hf]; rfl

lemma HasModel.baseChange
    {f : R[X] →+* S[X]} (hb : HasModel b f)
    {F' : Cube α ⥤ SFT (Sp T[X])} {g : S[X] →+* T[X]}
    (a : SFT.CartNat (Sp.map g) F' F) (hg : X ∣ g X) :
    HasModel (b.baseChange a hg) (g.comp f) := by
  obtain ⟨G,a',c,hf,h,rfl⟩ := hb
  refine ⟨G, (a.comp a').cast (Sp.map_comp _ _).symm, c,
    hg.trans (map_dvd g hf), h, ?_⟩
  rfl

lemma HasModel.factor {f : R[X] →+* S[X]} (hb : HasModel b f)
    {g : T[X] →+* S[X]} (hg : X ∣ g X)
    (d : R[X] →+* T[X]) (hd : X ∣ d X) (e : g.comp d = f) :
    HasModel b g := by
  obtain ⟨G,a,c,hf,h,rfl⟩ := hb
  let u := SFT.cartNat G (Sp.map d)
  let v := a.factor u (Sp.map g) (by rw [← Sp.map_comp, e])
  refine ⟨_,v,c.baseChange u hd,hg,fun i =>
    IsProjective.of_isPullback (u.app i).pb (h i),?_⟩
  apply Beacon.ext
  funext i
  rw [Beacon.baseChange_face, Beacon.baseChange_face, Beacon.baseChange_face]
  change (((v.app _).hom ≫ (u.app _).hom) : _ → _) ⁻¹' _ = _
  rw [SFT.CartNat.factor_hom]
  rfl

/-- If t extends as c⁻¹X, it also does as (c e)⁻¹X. -/
lemma HasModel.rotate {φ : R →+* S} {s : S}
    (hb : HasModel b (scale φ s))
    {s' : S} (e : R) (he : φ e * s' = s) :
    HasModel b (scale φ s') := by
  apply hb.factor (dvd_scale ..) (scale (.id _) e) (dvd_scale ..)
  rw [scale_comp, he]
  rfl

/-- Over a localization S of R, one can build a projective beacon model
over R with re-scaled parameter, for any toric beacon on a projective cube.
Used both for generic k(u) and in families over Λ ⊗ ℚ. -/
class Fortify : Prop where
  exists_scale
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    {α : Type} [Finite α] {r : ℕ}
    {F : Cube α ⥤ SFT (Sp S[X])} (b : Beacon F r)
    (ht : Toric b)
    (hp : ∀ i, IsProjective (F.obj i).π) :
    ∃ (d : M) (s : S),
      algebraMap R S d.val * s = 1 ∧
      HasModel b (scale (algebraMap R S) s)

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
