module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Choir
public import OAI.NumberTheory.Langlands.WeightMonodromy.Mosaic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Prism
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs

/-!
# Rectangles from a Reed

Definitions for assembling folded rectangles. Fold to **one** fixed
fundamental slope interval at the rational prime, independent of field
and embedding. A layout here is piecewise in the slope only, since we need
no angle variation except cropping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open Analysis.Langlands.Square MT NumberField MeasureTheory

namespace Mesh

/-- Static branch labels. First coordinate i: actual slope larger than
folded one by i L. Second coordinate: Galois element; actual input to
the embedding is obtained by applying this element. -/
abbrev Tag (G : Type) := ℤ × G

abbrev Tags (G : Type) := Multiset (Tag G)

def L (p : ℕ) : ℝ := Real.log p

/-- Folding interval. -/
def shell (p : ℕ) := Set.Ico 0 (L p)

/-- Unfolded slope. -/
def rise (p : ℕ) (s : ℝ) (i : ℤ) := s + i * L p

open Classical in
/-- Layout for a profile with scale N: multiplicity at a folded slope is
given by the integer part of scaled occupation at the unfolded slope.
The choice off the fundamental interval doesn't matter. -/
def sketch {G : Type} (p : ℕ) (x : StepProfile G) (N : ℝ) :
    SimpleFunc ℝ (Tags G) :=
  Classical.epsilon fun f => ∀ s ∈ shell p, ∀ a : Tag G,
    (f s).count a = ⌊x (rise p s a.1) a.2 * N⌋₊

/-- In particular, constant order slots on a band. -/
def stamp {G : Type} (p : ℕ) (J : Band G) (n : ℕ) :=
  sketch p (J.profile n) 1

variable {p : ℕ} [Fact p.Prime] {K : GField}

def twistEmb (σ : K →+* Cp p) (g : K.G) : K →+* Cp p :=
  σ.comp g.toRingHom

/-- Branch equation for one label. -/
def letter (σ : K →+* Cp p) (a : Tag K.G) :=
  AinfOrder.branch p (twistEmb σ a.2) (-a.1)

/-- Product for a local layout, including d full digit levels. -/
def word (σ : K →+* Cp p) (w : Tags K.G) (d : ℕ) : AinfOrder p K :=
  (w.map (letter σ)).prod * p ^ d

end Mesh

namespace Reed

open Mesh

variable {p : ℕ} [Fact p.Prime] {K : GField}
  {B : Bank} {mode : Mode} {O : Optic B p mode} (R : Reed O)

/-- Listen to a given slot at the integer probe. -/
def listenAt (K : GField) (x : AinfOrder p K) (f : Image) : Echo B.geo (𝓞 K) :=
  (R.slot K f x).run (mic p K)

/-- For a slope region and one coefficient. -/
def noteAt (K : GField) (x : AinfOrder p K) (s : Cut) (t : ℝ) (I : Set ℝ) :=
  R.listenAt K x (Slots.plate I s t)

variable (σ : K →+* Cp p)

def localAt (w : Tags K.G) (d : ℕ) :=
  R.noteAt K (word σ w d)

/-- Folded rectangle for a layout, d full digits, on angular mask s,
temperature t, slope region I (usually the folding interval). -/
def mosaic (w : SimpleFunc ℝ (Tags K.G)) (d : ℕ) (s : Cut) (t : ℝ) :=
  Mosaic.assemble (fun a => R.localAt σ a d s t) w

/-- Elementary slots at an embedding. Automatically handles arbitrary
angle sets via measurable hull. -/
def compose : Slots B.geo K where
  box J s n t := R.mosaic σ (stamp p J n) 0 (toMeasurable ω s) t (shell p)

/-- Elementary jets for this geometry. -/
def jets : Jets B.geo p where
  slots _ τ := R.compose τ

end Reed

end OAI.NumberTheory.Langlands.WeightMonodromy

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN MT

variable {p : ℕ} [Fact p.Prime]

instance {g : Geo finiteKit} : Nonempty (Jets g p) :=
  ⟨⟨fun _ _ => ⟨fun _ _ _ _ => ⊥⟩⟩⟩

variable {B : Bank} {mode : Mode}

-- A canonical recipe. Opaque for cheap downstream comparisons.
opaque pickJets (O : Optic B p mode) :
    {D : Jets B.geo p // Nonempty (Reed O) → ∃ R : Reed O, D = R.jets} := by
  classical
  by_cases h : Nonempty (Reed O)
  · exact ⟨h.some.jets, fun _ => ⟨_,rfl⟩⟩
  · exact ⟨Classical.ofNonempty, fun r => (h r).elim⟩

/-- Build jets from an optic. -/
def makeJets (O : Optic B p mode) : Jets B.geo p :=
  (pickJets O).1

lemma makeJets_eq (O : Optic B p mode) (h : Nonempty (Reed O)) :
    ∃ R : Reed O, makeJets O = R.jets :=
  (pickJets O).2 h

end OAI.NumberTheory.Langlands.WeightMonodromy
