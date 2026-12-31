module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting

/-!
# A packet source, at fixed positive width

The compression of an entropy tile into packet arithmetic, calibrated
on single-label slots. Before cutting in any horizontal directions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {K P : GField} {r : Request K P} (s : Press r) (Ω : Type) (D : ℝ)

structure Source extends Dawn.Cartridge s.rooms (s.tile D) Ω

namespace Source
variable {s Ω D} (A : Source s Ω D)

structure Good (l : Panel.Law Ω) : Prop extends A.toCartridge.Valid l where
  law : s.Law
  width : 0 < D
  recognize {l w : ℝ} (hl : l ∈ Set.Ioc 0 (1/10)) (hw : 0 < w)
      (h : w * logPrime r.anchor ≤ D) (g : K.G) (b : ℝ) :
    A.comp.Rec (s.ink.cue D (Fold.atom g b l w))

/-- Packet generic mark. -/
def pad (x : StepProfile K.G) : A.L :=
  (A.comp.S (s.ink.cue D x)).gt 0

/-- A solar point observed at the packet, through the local comparison. -/
def color (v) (x : StepProfile K.G) (T t : ℝ) : A.hall v :=
  (A.resonance v).R t ((s.prism D v).send ((s.ink.cue D x).scale T))

/-- Color recovers pad specializations at high amplitude. -/
structure Dye (x : StepProfile K.G) : Prop where
  le (v) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (hle : t ≤ T) :
    A.color v x T t ≤ (A.hall v).prism.strip 0 t (A.pad x)
  rank : rk (A.pad x) = x.mass
  bound (v) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (hle : t ≤ T) :
    gap ((A.hall v).prism.strip 0 t (A.pad x)) (A.color v x T t) ≤ x.mass*t*(t/T)

end Source
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
