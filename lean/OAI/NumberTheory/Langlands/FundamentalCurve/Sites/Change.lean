module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Label

/-!
# Gauge coherence for associated bundles
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

namespace TransLaw.Hom

variable {L M : TransLaw D G} (a : L.Hom M)

def push (φ : G →ₜ* H) : (L.push φ).Hom (M.push φ) where
  val X := ⟨fun x => φ (a.val X x), φ.continuous.comp (a.val X).continuous⟩
  natural f x := by
    change φ _ * φ _ = φ _ * φ _
    rw [← map_mul, ← map_mul, a.natural]

/-- Sheet isomorphism (invertible by SheetMap.change_iso). -/
def sheet (σ : Sheeting G S) : SheetMap (L.push σ) (M.push σ) :=
  .change (a.push σ)

def bundle (V : SheetRep σ ι) :
    (V.bundle L).Gauge ((V.bundle M).reindex (a.sheet σ)) where
  val X := V.mat.comp (a.val X)
  natural f x s := by
    change V.mat (a.val _ x) (σ _ s) * V.mat _ s = V.mat _ (σ _ s) * V.mat _ s
    rw [← V.mat_mul, ← V.mat_mul, a.natural]

theorem sheet_natural {r} (h : SheetEquivariance σ τ r) :
    (a.sheet τ).comp (h.sheet L) = (h.sheet M).comp (a.sheet σ) :=
  SheetMap.ext (by funext X x s; exact (h (a.val X x) s).symm)


theorem bundle_natural {V : SheetRep σ ι} {W : SheetRep σ j}
    {m} (h : V.Intertwines W m) :
    (a.bundle W).hom.comp (h.hom L) =
      ((h.hom M).reindex (a.sheet σ)).comp (a.bundle V).hom :=
  SheetBundle.Hom.ext (by
    funext X; exact ContinuousMap.ext fun x => funext fun s => (h (a.val X x) s).symm)

theorem bundle_reindex (V : SheetRep σ ι) {r} (h : SheetEquivariance τ σ r)
    (X) (x) (s) :
    (a.bundle (V.reindex h)).val X x s = (a.bundle V).val X x (r s) := rfl

/-- Compatibility of pushed-forward gauge (on the total space). -/
theorem bundle_flat [Fintype S] [DecidableEq S] (V : SheetRep σ ι)
    (X) (x) (t b s i) :
    ((a.push V.flat).val X x).val (t,b) (s,i) =
      if (a.sheet σ).val X x s = t then ((a.bundle V).val X x s).val b i else 0 :=
  V.flat_apply ..

end TransLaw.Hom


namespace Pseudo.Label

variable {C : Type} [SmallCategory C] {A : C → Type}
  [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
variable {P : Pseudo k C} (L : P.Label A) {i m l : C}

/-- Compare pullback by inflation with pullback geometrically. -/
def sheet (f : i ⟶ m) (σ : Sheeting (A m) S) :
    ((L.T i).push (σ.comp (L.forward f))).Hom (((L.T m).push σ).pull (P.map f)) :=
  (L.gauge f).push σ

def bundle (f : i ⟶ m) {σ : Sheeting (A m) S} (V : SheetRep σ ι) :
    ((V.pull (L.forward f)).bundle (L.T i)).Gauge
      (((V.bundle (L.T m)).pull (P.map f)).reindex (.change (L.sheet f σ))) :=
  (L.gauge f).bundle V

-- Both are natural, compatible with reindexing and pushforward as above.
-- Coherence on identities and compositions, in frame coordinates:

theorem sheet_id (σ : Sheeting (A i) S) (X) (x) :
    (L.sheet (𝟙 i) σ).val X x = ((L.T i).push σ).trans (P.unit X) x :=
  congrArg σ (L.gauge_id X x)

theorem bundle_id {σ : Sheeting (A i) S} (V : SheetRep σ ι) (X) (x) :
    (L.bundle (𝟙 i) V).val X x = (V.bundle (L.T i)).mat (P.unit X) x :=
  congrArg V.mat (L.gauge_id X x)


theorem sheet_comp (f : i ⟶ m) (g : m ⟶ l) {h} (e : f ≫ g = h)
    (σ : Sheeting (A l) S) (X) (x) :
    (L.sheet h σ).val X x =
      ((L.T l).push σ).trans (P.mult f g e X) x *
      (L.sheet g σ).val ((P.map f).obj X) x *
      (L.sheet f (σ.comp (L.forward g))).val X x := by
  change σ ((L.gauge h).val X x) = _
  rw [L.gauge_comp f g e, map_mul, map_mul]; rfl

theorem bundle_comp (f : i ⟶ m) (g : m ⟶ l) {h} (e : f ≫ g = h)
    {σ : Sheeting (A l) S} (V : SheetRep σ ι) (X) (x) (s) :
    let Y := (P.map f).obj X
    let t := (L.sheet f (σ.comp (L.forward g))).val X x s
    let u := (L.sheet g σ).val Y x t
    (L.bundle h V).val X x s =
      (V.bundle (L.T l)).mat (P.mult f g e X) x u *
      (L.bundle g V).val Y x t *
      (L.bundle f (V.pull (L.forward g))).val X x s := by
  intro Y t u
  change V.mat ((L.gauge h).val X x) s = _
  rw [L.gauge_comp f g e, V.mat_mul, V.mat_mul]; rfl

end Pseudo.Label
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
