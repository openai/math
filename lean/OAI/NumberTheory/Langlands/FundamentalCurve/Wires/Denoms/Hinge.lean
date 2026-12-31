module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Sends
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Cash alignment survives any re-padding
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {D : W.Denoms} {X Y Z : W.C} {J : Type} {τ : J → G.Z}

@[expose] public section

/-- Sampled cash. -/
def Runs (D : W.Denoms) (τ : J → G.Z) (d : J → Mor X X) : Prop :=
  ∃ f, D.Sends f ∧ ∀ j, f (τ j) = d j

/-- Samples that pair into cash. -/
def Fits (D : W.Denoms) (τ : J → G.Z) (x : J → Mor X X) (y : J → Mor Y Y) : Prop :=
  D.Runs τ (fun j => x j ⊗ₐ y j)

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]
variable {x : J → Mor X X} {y : J → Mor Y Y}

lemma Runs.wl (h : D.Runs τ x) (Z) :
    D.Runs τ (fun j => Z ◁ₐ x j) :=
  let ⟨_,a,e⟩ := h; ⟨_, a.wl _, fun j => by rw [e]⟩

lemma Runs.slide (h : D.Runs τ x) {e : IsoA X Y} (c : W.score.Clear e.hom)
    (a : ∀ j, x j ≫ₐ e.hom = e.hom ≫ₐ y j) :
    D.Runs τ y := by
  obtain ⟨_,p,r⟩ := h
  refine ⟨_,(Sends.horizontal (W.clear_inv c).strict).seq
    (p.seq (Sends.horizontal c.strict)), fun j => ?_⟩
  rw [r,a]; simp

lemma Fits.symm (h : D.Fits τ x y) : D.Fits τ y x :=
  Runs.slide h (W.clear_tBraid ..) (fun _ => tBraid_nat ..)

lemma Fits.wl (h : D.Fits τ x y) (Z) : D.Fits τ (fun j => Z ◁ₐ x j) y :=
  (Runs.wl h Z).slide (e := (tAssoc ..).symm)
    (W.clear_inv (W.clear_tAssoc ..)) (fun _ => tAssoc_inv_nat (aid Z) _ _)

lemma Fits.wr (h : D.Fits τ x y) (Z) : D.Fits τ (fun j => x j ▷ₐ Z) y :=
  Runs.slide (h.symm.wl Z).symm (e := (tAssoc ..).symm)
    (W.clear_inv (W.clear_tAssoc ..)) (fun _ => tAssoc_inv_nat _ (aid Z) _)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
