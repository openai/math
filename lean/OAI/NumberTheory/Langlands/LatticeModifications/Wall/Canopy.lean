module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard

/-! Canopies of badges and propagation under level raising. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Set

variable {R : Roster} {S : Shape R}


namespace Shape

class CanopyAPI (S : Shape R) : Prop where
  represents {l : ℕ} [NeZero l] {s} : (S.gd l).Eye (S.overhead l) s →
    ∃ b : Badge S (baseAlg R.k), s = b.canopy l
  propagate {l m : ℕ} [NeZero l] [NeZero m] {b : Badge S (baseAlg R.k)}
    (hb : (S.gd l).Eye (S.overhead l) (b.canopy l)) (h : (l : ℕ∞) ≤ m) :
    (S.gd m).Eye (S.overhead m) (b.canopy m) ∧
    ptMap (S.forget h) ⁻¹' b.canopy l = b.canopy m

end Shape

variable {ι : Type} {b : ι → Badge S (baseAlg R.k)} {l : ℕ}

lemma Orchard.gaze (h : Orchard b l) (i) :
    (S.gd l).Eye (S.overhead l) ((b i).canopy l) :=
  ⟨(S.gd l).isClosed_hull _,(S.gd l).stable_hull _,h.dim i,h.irred i⟩

variable [S.CanopyAPI] [NeZero l]

lemma Orchard.pull (h : Orchard b l) {m : ℕ} [NeZero m] (hle : (l : ℕ∞) ≤ m) :
    Orchard b m ∧ ∀ i, ptMap (S.forget hle) ⁻¹' (b i).canopy l = (b i).canopy m := by
  have p i := Shape.CanopyAPI.propagate (h.gaze i) hle
  refine ⟨⟨?_,fun i => (p i).1.irred,fun i => (p i).1.dim⟩,fun i => (p i).2⟩
  intro i j hij
  rw [← (p i).2,← (p j).2]
  exact (h.apart hij).preimage _

lemma Shape.exists_orchard [ChartDimAPI R.k] [S.BedAPI]
    {s} (hc : IsClosed s) (hs : (S.gd l).Stable s)
    (hd : Cup.Slim s (S.overhead l)) :
    ∃ (n : ℕ) (b : Fin n → Badge S (baseAlg R.k)),
      Orchard b l ∧ s = ⋃ i, (b i).canopy l := by
  have g := S.bed l
  obtain ⟨n,t,e,ht,apart⟩ := g.split hc hs (hd.dim_red g.charted hc)
  choose b hi using fun i => Shape.CanopyAPI.represents (ht i)
  obtain rfl : t = _ := funext hi
  exact ⟨_,b,⟨apart,fun i => (ht i).irred,fun i => (ht i).dim⟩,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
