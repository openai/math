module

public import OAI.NumberTheory.Langlands.Probe.MeshSub
public import OAI.NumberTheory.Langlands.DG.Rotor

/-!
# Factorial mesh towers
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe
open _root_.CategoryTheory DG Filter

/-- A cofinal sequence of factorial meshes. -/
structure March where
  n : ℕ → ℕ
  increasing : Monotone n
  tendsto : Tendsto n atTop atTop

namespace March

def basic : March := ⟨id,monotone_id,tendsto_id⟩
def fromN (m : ℕ) : March := ⟨(· + m),fun _ _ h => Nat.add_le_add_right h m,tendsto_add_atTop_nat m⟩

variable (p : March) (ι : Type)

abbrev zoom (k : ℕ) : Zoom ι := Zoom.factorial ι (p.n k)

lemma step (k) : (p.zoom ι k).Sub (p.zoom ι (k+1)) :=
  Zoom.factorial_sub _ (p.increasing k.le_succ)

variable {ι} (d : ι → ℕ)

lemma sub [Finite ι] (u : Zoom ι) :
    ∀ᶠ k in atTop, u.Sub (p.zoom ι k) :=
  p.tendsto.eventually (Zoom.eventually_factorial u)

lemma index [Finite ι] (x : ι → ℚ) :
    ∀ᶠ k in atTop, ∃ a, (p.zoom ι k).index a = x :=
  p.tendsto.eventually (Zoom.eventually_factorial_index x)

lemma height {z : ι → ℂ} (hz : z ∈ upper) (i) :
    Tendsto (fun k => ((p.zoom ι k).param z i).im) atTop atTop :=
  (Zoom.tendsto_factorial_im hz i).comp p.tendsto

abbrev rotor (T : DGCat) : Rotor (cat ℚ d T) where
  cat _ := cat ℤ d T

  d k := (p.step _ k).res d T
  r k := (p.zoom ι k).mesh d T
  comp k := (p.step _ k).res_mesh d T

abbrev tower (T : DGCat.{0}) [Stable T] : Tower (cat ℚ d T).triCat :=
  { (p.rotor d T).tower with
    D := fun _ => (cat ℤ d T).triCat
    f := fun k => ((p.step _ k).res d T).h
    r := fun k => ((p.zoom ι k).mesh d T).h }

end March

/-- Milnor gluing seam. -/
class MarchAPI : Prop where
  milnor (p : March) {ι : Type} [Finite ι] (d : ι → ℕ) (T : DGCat.{0}) [Stable T] :
    (p.tower d T).Milnor

end OAI.NumberTheory.Langlands.Probe
