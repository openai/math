module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.TestBlocks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutes
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntermediateVertices

/-!
# Set list

Itineraries over compact patches. *Arithmetic estimates* H.6, K3.1.
Use an arbitrary origin for intermediate vertices: either absolute
or centered coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Filter _root_.Topology

variable [Digit]

/-- Value of the center in the coordinate for placing vertices.
May be zero. For absolute coordinates include the center. -/
structure Origin (V : Chapel) where
  center (j : V.J) : V.A
  loc (j : V.J) : V.T → ℂ
  continuous (j) : Continuous (loc j)

instance {V : Chapel} : Zero (Origin V) := ⟨⟨fun _ => 0, fun _ _ => 0, fun _ => continuous_const⟩⟩

/-- Core itinerary. Include a shift for absolute coordinates. -/
structure TestFamily {V : Chapel} (O : Origin V) where
  Z : Type
  keys : Z → TiltedLaw
  chord (j : V.J) : ShearRoutes (V.f j).brass.gen Z
  schedule : V.BlockOrders
  /-- When true, Clear asks also for gaps at c
  (for a packet selection: on comparison packets too). -/
  strict : Prop

abbrev Scene (V : Chapel) := V.T × TiltedLaw.wind × (V.J → ℂ)

instance : Finite TiltedLaw.wind := TiltedLaw.wind_finite

namespace TestFamily
variable {V : Chapel} {O : Origin V} (L : TestFamily O)

abbrev stem (j : V.J) := (L.chord j).line

def point (j : V.J) (t : V.T) (i : ℂ) (z : L.Z) : ℂ :=
  TiltedLaw.set i (L.keys z) - O.loc j t

def node (j : V.J) (t : V.T) (i : ℂ) (a : (V.f j).I) (b : Fin ((L.stem j a).n+1))
    (u : ℂ) : ℂ :=
  Stop.read (L.point j t i) u ((V.f j).P.aux t) ((L.stem j a).stop b)

def Gaps (j : V.J) (t : V.T) (i : ℂ) (δ : ℝ) (u : ℂ) : Prop :=
  ∀ a (b : Fin (L.stem j a).n), δ < dist (L.node j t i a b.castSucc u) (L.node j t i a b.succ u)

def Marked : Prop := L.strict ∧ ∀ j, (L.chord j).Clean
def Minted : Prop := L.Marked ∧ L.schedule = V.baseline

structure Clear (x : Scene V) (δ : ℝ) : Prop where
  holes (j : V.J) (a : (V.f j).I) (b) (hb : (L.stem j a).stop b ≠ .start) (h) :
    δ < dist (L.node j x.1 x.2.1 a b 0) ((V.f j).hole h x.1)
  gaps (j : V.J) : L.Gaps j x.1 x.2.1 δ 0
  at_c (strict : L.strict) (j : V.J) : L.Gaps j x.1 x.2.1 δ (x.2.2 j)

def By (j : V.J) (R : (V.f j).P.Y → (V.f j).P.Y → Prop)
    (x : Scene V) (y : (V.f j).P.Y) : Prop :=
  (V.f j).P.co y = (x.1,x.2.2 j) ∧
    (L.chord j).By R (L.point j x.1 x.2.1) y

def Plays (x : Scene V) (j : V.J) (y : (V.f j).P.Y) : Prop :=
  L.By j (Stride (V.f j).P.co) x y

lemma Clear.mono {x : Scene V} {δ δ'} (h : L.Clear x δ) (le : δ' ≤ δ) : L.Clear x δ' where
  holes j a b hb i := le.trans_lt (h.holes j a b hb i)
  gaps j a b := le.trans_lt (h.gaps j a b)
  at_c strict j a b := le.trans_lt (h.at_c strict j a b)

lemma continuous_node (j a b) {f : Scene V → ℂ} (hf : Continuous f) :
    Continuous (fun x : Scene V => L.node j x.1 x.2.1 a b (f x)) := by
  unfold node
  cases (L.stem j a).stop b
  · exact hf
  · exact (V.f j).P.aux_cont.comp continuous_fst
  · simp only [Stop.read,point,TiltedLaw.set]
    have := O.continuous j
    fun_prop

end TestFamily
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
