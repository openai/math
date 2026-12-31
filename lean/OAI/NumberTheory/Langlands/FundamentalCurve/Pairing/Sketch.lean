module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Runs

/-! # Sketches: entries without transverse condition -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P]
variable (L : Orders D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
variable [Lattice P] {L X} {d : Deco X.base.unop}
open Filter Topology

/-- Sketch for a pair at a fixed raw tensor sequence, with a specified
meromorphic sequence; no transverse condition or bills. -/
def Sketch (r : Reach L X d) (t : K.T n) (p : P) (x : ℕ → K.TRaw b)
    (z : ℕ → Trop k d.Mer) : Prop :=
  ∃ (s : L.S) (ρ : P) (ε : ℕ → ℝ), 0 ≤ ρ ∧ L.Fits s ρ ∧ (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ i, Close m t (ε i) (x i)) ∧
    ∀ i, ∃ E, Writes L X F s (x i) p (ε i • ρ) E ∧ r.eval s E = z i

variable {F m} {r : Reach L X d} {t : K.T n} {p : P} {x : ℕ → K.TRaw b} {z : ℕ → Trop k d.Mer}

lemma Runs.sketch (h : Runs F m r t p z) : ∃ x, Sketch F m r t p x z := by
  obtain ⟨s,ρ,ε,h⟩ := h
  choose E a e using h.approx
  choose x c w using fun i => (a i).writes
  exact ⟨x,s,ρ,ε,h.nonneg,h.fits,h.pos,h.lim,c,fun i => ⟨_,w i,e i⟩⟩

lemma Sketch.close (h : Sketch F m r t p x z) :
    Tendsto (fun i => (m.marking b).mark (x i)) atTop (𝓝 ((m.marking b).goal t)) := by
  obtain ⟨_,_,_,_,_,_,l,c,_⟩ := h
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) c l)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
