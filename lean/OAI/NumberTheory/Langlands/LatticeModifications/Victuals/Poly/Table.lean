module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Paint
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Specializes

/-!
# Table sewing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}
variable {O : Layer S} {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)

local notation "X" => w.sailModel O h

namespace Quilt

variable {B I : Type} [Finite B] [Finite I]
    {l : Lace (w.sailModel O h).special.gd B I}
    {g : B → S.Panel → ℝ} (t : ∀ b i, Tile l b i (g b))
    (r : Rig (w.sailView O h))

def scan : Inspection (X).space where
  space := r.space
  over := r.over
  charted := r.charted
  ι := B × I
  finite := inferInstance
  coord p _ x := (t p.1 p.2).value (r.over.app x) (r.frames x)
  map p _ _ φ x := by
    unfold Tile.value
    rw [read_map, ← (X).map.naturality, ← r.over.naturality]
    exact congrArg (read _ _) (funext (r.teeth_map φ x))

variable [LinearOrder I]
    (valid : l.Valid)
include valid in
lemma fret (b i) :
    Fret («X» := (w.sailModel O h).farm) l (scan w h t r) (b,i) (t b i).rate b i where
  pos := (t b i).live.1
  reads V z j y eqn hx := by
    constructor
    · exact fun lt => (t b i).expired valid V _ (r.frames z) j y eqn hx lt
    · rintro rfl
      exact (t b i).priced valid V _ (r.frames z) y eqn hx

variable [IsIso (O.space.coreProj R.p)]

def setting : Tables O B I where
  polynomial b i := draw (t b i).P
  rate b i := (t b i).rate

include valid in
lemma served :
    Tables.Reads w h (setting w h t) l g (scan w h t r) (fun b i => (b,i)) where
  pos b i := (t b i).live.1
  rat b i := by
    obtain ⟨q,hq⟩ := (t b i).live.2
    exact ⟨q,hq.symm⟩
  fret := fret w h t r valid
  vanish V _ x δ e zero d b i :=
    (congrArg (trill V (t b i).rate d) ((t b i).vanish x δ e zero)).trans (trill.zero ..)
  pull V alg x δ e nz := by
    have := V.closed_perfect R.p
    obtain ⟨z,ez,vz⟩ := r.lifts x e.toHarness
    refine ⟨z, ez, fun d b i => ?_⟩
    have va : (t b i).value (r.over.app z) (r.frames z) = (t b i).value x e.toHarness :=
      congrArg₂ (read (t b i).P) (congrArg _ ez) vz
    exact ((t b i).pull V x δ e nz d).trans
      (congrArg (fun a => _ + trill V (t b i).rate _ a) va.symm)

end Quilt

lemma tablesLaw [ProperDescent R.k] [ChartedAPI R.k]
    (line : IsAffine R.line)
    (atlas : ∀ l : ℕ, IsAffine (S.atlas l))
    (meadow : Charted (R.meadow (Pins S))) :
    TablesLaw S where
  sew {O} plain {_} w h season {B I} _ _ _ l valid p g pos rat eqn := by
    have affine : IsAffine O.space := by
      have pair := IsAffine.of_pullback (prod.isPullback ..) line (atlas O.level) .pt
      exact pair.of_iso (asIso O.forget).symm
    have := season.layer.charted.isPerfect R.p
    have := affine.isIso_coreProj R.p
    have live (b j) : Live (g b j) := by
      obtain ⟨q,hq⟩ := rat b j
      exact ⟨pos b j,q,hq.symm⟩
    let t (b) (i) := (tiled l affine season valid b i (eqn b) (live b)).some
    exact ⟨_, _, _, Quilt.served w h t
      (Rig.make _ season.climate.charted meadow) valid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
