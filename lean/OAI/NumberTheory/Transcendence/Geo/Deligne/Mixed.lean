module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightOps
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB

/-!
# Opposition and strictness

`Geo.Mixed` node. On any cell over a subfield of ℂ, `W`, `F`, and `barF`
on Betti cohomology are opposed. Also records filtered comparisons for
weights; for the Hodge filtrations, see `HodgeComparison`.

Consequences: strictness for W, F, FD.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups

variable {K L : Type} [Field K] [Field L]

namespace Cell
open Geo

variable (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Complex conjugation of coefficients. -/
abbrev barB : X.HB (Sp.pt s) ℂ i →ₗ⋆[ℂ] X.HB (Sp.pt s) ℂ i :=
  X.coeffB (Sp.pt s) i (starRingEnd ℂ)

def barF (p : ℤ) : Submodule ℂ (X.HB (Sp.pt s) ℂ i) :=
  (X.F s i p).comap (X.barB s i)

lemma mem_barF (p : ℤ) (x) :
    x ∈ X.barF s i p ↔ X.barB s i x ∈ X.F s i p := Iff.rfl

lemma barB_barB (x) : X.barB s i (X.barB s i x) = x := by
  unfold barB
  rw [← coeffB_comp, show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from
    RingHom.ext fun _ => star_star _, coeffB_id]

lemma barB_castB (x) :
    X.barB s i (X.castB (Sp.pt s) i ℚ ℂ x) = X.castB (Sp.pt s) i ℚ ℂ x := by
  rw [barB, ← coeffB_algebraMap, ← coeffB_comp,
    Subsingleton.elim ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)]

lemma barB_mem_W [ZigComparison] (w) (x) :
    X.barB s i x ∈ X.W s ℂ i w ↔ x ∈ X.W s ℂ i w :=
  ⟨fun h => X.barB_barB s i x ▸ postS_mem_W (starRingEnd ℂ).toAddMonoidHom h,
   fun h => postS_mem_W _ h⟩

lemma tripleMap_barB [ZigComparison] :
    TripleMap (X.W s ℂ i) (X.F s i) (X.barF s i)
      (X.W s ℂ i) (X.barF s i) (X.F s i) (X.barB s i) where
  mapW w := Submodule.map_le_iff_le_comap.mpr fun x => (X.barB_mem_W s i w x).mpr
  mapF p := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [mem_barF, barB_barB]
  mapG _ := Submodule.map_le_iff_le_comap.mpr le_rfl

end Cell

namespace Geo
open Deligne

abbrev basisWeight (s : K →+* ℂ) (R : Type) [AddCommGroup R] :=
  snTest ((anSites s).constants R)

class Mixed : Prop extends HodgeComparison where
  opposed {K : Type} [Field K] (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    IsOpposed (X.W s ℂ i) (X.F s i) (X.barF s i)
  viaW {K : Type} [Field K] (s : K →+* ℂ) :
    (weightTest s ℂ).via.Qiso
  unitW {K : Type} [Field K] (s : K →+* ℂ) (w : ℤ) :
    (Deligne.unit ((basisWeight s ℂ).level w)).Qiso

end Geo

namespace Cell
open Geo

lemma isOpposed [Mixed] (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    IsOpposed (X.W s ℂ i) (X.F s i) (X.barF s i) :=
  Mixed.opposed ..

variable {X Y : Cell (SchFT K)} {Z : Cell (SchFT L)} {i j d : ℤ}
    {s : K →+* ℂ} {t : L →+* ℂ} {σ : K →+* L}
    {a : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Z.HB (Sp.pt t) ℂ j}

/-- Morphism preserving all three filtrations. -/
abbrev MapsHodge (s : K →+* ℂ) (t : L →+* ℂ)
    (a : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Z.HB (Sp.pt t) ℂ j) :=
  TripleMap (X.W s ℂ i) (X.F s i) (X.barF s i)
    (Z.W t ℂ j) (Z.F t j) (Z.barF t j) a

lemma mapsHodge_of
    (h : ∀ x, Z.barB t j (a x) = a (X.barB s i x))
    (hW : ∀ ⦃w x⦄, x ∈ X.W s ℂ i w → a x ∈ Z.W t ℂ j w)
    (hF : ∀ ⦃p x⦄, x ∈ X.F s i p → a x ∈ Z.F t j p) :
    MapsHodge s t a where
  mapW _ := Submodule.map_le_iff_le_comap.mpr fun _ hx => hW hx
  mapF _ := Submodule.map_le_iff_le_comap.mpr fun _ hx => hF hx
  mapG _ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_barF, h]; exact hF hx

section Maps

variable [Comparison]

lemma mapsHodge_pullB (s : K →+* ℂ) (i : ℤ) (f : X ⟶ Y) :
    MapsHodge s s (pullB (Sp.pt s) ℂ i f) :=
  mapsHodge_of (coeffB_pullB _ _ _ _)
    (fun _ _ => pullB_mem_W f) (fun _ _ => pullB_mem_F f)

lemma Along.mapsHodge_pullB (i : ℤ) (h : t.comp σ = s) (f : Along Z X (Sp.map σ)) :
    MapsHodge s t (f.pullB ℂ i (hol_pt_comp h)) :=
  mapsHodge_of (f.coeffB_pullB i _ _)
    (fun _ _ => f.pullB_mem_W _) (fun _ _ => f.pullB_mem_F h)

lemma mapsHodge_shiftB (X : Cell (SchFT K)) (s : K →+* ℂ) (h : d+j=i) :
    MapsHodge s s (X.shiftB (Sp.pt s) ℂ h).toLinearMap :=
  mapsHodge_of (fun x => (X.shiftS_postS _ ℂ h _ x).symm)
    (fun _ x => (shiftB_mem_W_iff h x).mpr)
    (fun _ x => (X.shiftB_mem_F s h x).mpr)

lemma mapsHodge_δB (s : K →+* ℂ) (f : X ⟶ Y) (h : i+1=j) :
    MapsHodge s s (δB (Sp.pt s) ℂ f h) :=
  mapsHodge_of (fun x => (δS_postS _ ℂ f _ h x).symm)
    (fun _ _ => δB_mem_W f h) (fun _ _ => δB_mem_F f h)

end Maps

namespace MapsHodge

variable [Mixed] (h : MapsHodge s t a)
include h

lemma map_W (w) : (X.W s ℂ i w).map a = LinearMap.range a ⊓ Z.W t ℂ j w :=
  h.strictW (X.isOpposed ..) (Z.isOpposed ..) w

lemma map_F (p) : (X.F s i p).map a = LinearMap.range a ⊓ Z.F t j p :=
  h.strictF (X.isOpposed ..) (Z.isOpposed ..) p

lemma spanMap_FD_strict (b : X.HD i →ₛₗ[σ] Z.HD j) (e : t.comp σ = s)
    (hb : ∀ x, Z.period t j (b x) = a (X.period s i x)) (p) :
    (X.FD i p).spanMap b = Submodule.spanMap b ⊤ ⊓ Z.FD j p := by
  let : RingHomCompTriple σ t s := ⟨e⟩
  subst s
  have hs (u : Submodule K (X.HD i)) :
      (u.spanMap b).spanMap (Z.period t j) = (u.spanMap (X.period (t.comp σ) i)).map a := by
    rw [← Submodule.spanMap_eq_map, Submodule.spanMap_spanMap, Submodule.spanMap_spanMap]
    exact congrArg (fun g => u.spanMap g) (LinearMap.ext hb)
  apply (Z.isBC_period t j).spanMap_injective
  rw [(Z.isBC_period t j).spanMap_inf, hs, hs, (X.isBC_period _ i).spanMap_top, Submodule.map_top]
  exact h.map_F p

omit h
lemma map_FD {Y : Cell (SchFT K)} {a : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Y.HB (Sp.pt s) ℂ j}

    (ha : MapsHodge s s a) (b : X.HD i →ₗ[K] Y.HD j)
    (hb : ∀ x, Y.period s j (b x) = a (X.period s i x)) (p) :
    (X.FD i p).map b = LinearMap.range b ⊓ Y.FD j p := by
  simpa only [Submodule.spanMap_eq_map, Submodule.map_top] using ha.spanMap_FD_strict b rfl hb p

end MapsHodge

section
variable [Mixed]

lemma map_FD_pullD (s : K →+* ℂ) (i : ℤ) (f : X ⟶ Y) (p : ℤ) :
    (Y.FD i p).map (pullD i f) = LinearMap.range (pullD i f) ⊓ X.FD i p :=
  (mapsHodge_pullB s i f).map_FD _ (period_pullD s i f) p

lemma map_FD_δD (s : K →+* ℂ) (f : X ⟶ Y) (h : i+1=j) (p : ℤ) :
    (X.FD i p).map (δD f h) = LinearMap.range (δD f h) ⊓ (cone f).FD j p :=
  (mapsHodge_δB s f h).map_FD _ (period_δD s f h) p

lemma Along.IsCart.spanMap_FD {f : Along Z X (Sp.map σ)} (hf : f.IsCart)
    (t : L →+* ℂ) (i p : ℤ) :
    (X.FD i p).spanMap (f.pullD i) = Z.FD i p := by
  rw [(f.mapsHodge_pullB (t := t) i rfl).spanMap_FD_strict _ rfl (f.period_pullD i rfl),
    (hf.isBC_pullD t i).spanMap_top, top_inf_eq]

end

/-! ### Weight strictness over fields of characteristic zero -/

variable (k : Type) [Field k] [CharZero k]

lemma isBC_coeffRat [HBFinite] (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    IsBC (algebraMap ℚ k) (X.coeffB (Sp.pt s) i (algebraMap ℚ k)) :=
  (X.isBaseChange_castB (Sp.pt s) i ℚ k).isBC

section

variable [Comparison]

lemma spanMap_W_rat (X : Cell (SchFT K)) (s : K →+* ℂ) (i w : ℤ) :
    (X.W s ℚ i w).spanMap (X.coeffB (Sp.pt s) i (algebraMap ℚ k)) = X.W s k i w :=
  X.span_castB_W s i w ℚ k

lemma W_top_iff_rat (X : Cell (SchFT K)) (s : K →+* ℂ) (i w : ℤ) :
    X.W s k i w = ⊤ ↔ X.W s ℚ i w = ⊤ := by
  rw [← (X.isBC_coeffRat k s i).spanMap_injective.eq_iff, spanMap_W_rat,
    (X.isBC_coeffRat k s i).spanMap_top]

lemma W_bot_iff_rat (X : Cell (SchFT K)) (s : K →+* ℂ) (i w : ℤ) :
    X.W s k i w = ⊥ ↔ X.W s ℚ i w = ⊥ := by
  rw [← (X.isBC_coeffRat k s i).spanMap_injective.eq_iff, spanMap_W_rat, Submodule.spanMap_bot]

lemma strict_W_iff_rat
    (b : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] Z.HB (Sp.pt t) ℚ j)
    (b' : X.HB (Sp.pt s) k i →ₗ[k] Z.HB (Sp.pt t) k j)
    (h : ∀ x, b' (X.coeffB (Sp.pt s) i (algebraMap ℚ k) x) =
      Z.coeffB (Sp.pt t) j (algebraMap ℚ k) (b x))
    (w : ℤ) :
    (X.W s k i w).map b' = LinearMap.range b' ⊓ Z.W t k j w ↔
      (X.W s ℚ i w).map b = LinearMap.range b ⊓ Z.W t ℚ j w := by
  rw [← (Z.isBC_coeffRat k t j).spanMap_injective.eq_iff, Submodule.spanMap_map h,
    spanMap_W_rat, (Z.isBC_coeffRat k t j).spanMap_inf,
    (X.isBC_coeffRat k s i).spanMap_range h, spanMap_W_rat]

end

variable [Mixed]

lemma map_W_pullB (s : K →+* ℂ) (i : ℤ) (f : X ⟶ Y) (w : ℤ) :
    (Y.W s k i w).map (pullB (Sp.pt s) k i f) =
      LinearMap.range (pullB (Sp.pt s) k i f) ⊓ X.W s k i w :=
  (strict_W_iff_rat k (pullB _ ℚ i f) _ (fun x => (coeffB_pullB _ _ _ _ x).symm) w).mpr
    ((strict_W_iff_rat ℂ (pullB _ ℚ i f) (pullB _ ℂ i f)
      (fun x => (coeffB_pullB _ _ _ _ x).symm) w).mp
      ((mapsHodge_pullB s i f).map_W w))

lemma Along.map_W_pullB (i : ℤ) (h : t.comp σ = s) (f : Along Z X (Sp.map σ)) (w : ℤ) :
    (X.W s k i w).map (f.pullB k i (hol_pt_comp h)) =
      LinearMap.range (f.pullB k i (hol_pt_comp h)) ⊓ Z.W t k i w :=
  (strict_W_iff_rat k (f.pullB ℚ i _) _ (fun x => (f.coeffB_pullB _ _ _ x).symm) w).mpr
    ((strict_W_iff_rat ℂ (f.pullB ℚ i (hol_pt_comp h)) (f.pullB ℂ i (hol_pt_comp h))
      (fun x => (f.coeffB_pullB _ _ _ x).symm) w).mp
      ((f.mapsHodge_pullB i h).map_W w))

lemma map_W_δB (s : K →+* ℂ) (f : X ⟶ Y) (h : i+1=j) (w : ℤ) :
    (X.W s k i w).map (δB (Sp.pt s) k f h) =
      LinearMap.range (δB (Sp.pt s) k f h) ⊓ (cone f).W s k j w :=
  (strict_W_iff_rat k (δB _ ℚ f h) _ (δS_postS _ ℚ f (algebraMap ℚ k).toAddMonoidHom h) w).mpr
    ((strict_W_iff_rat ℂ (δB _ ℚ f h) (δB _ ℂ f h)
      (δS_postS _ ℚ f (algebraMap ℚ ℂ).toAddMonoidHom h) w).mp
      ((mapsHodge_δB s f h).map_W w))

end Cell
end OAI.NumberTheory.Transcendence
