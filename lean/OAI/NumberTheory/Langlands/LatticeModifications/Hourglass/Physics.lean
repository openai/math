module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract

/-!
# Physics of retaining a plain insertion

Hourglass P5 physical vacuum. Each loss estimate on the ordinary
total column transfers to signed sections, up to the loss of
projection to the retained state (on all input columns). Thus no
dependence of transfer tolerances on grain count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Dust Supply Supply.Insert

class Physics : Prop where
  plain {N : Ac.{0}} [Tensor N] {F : Badges} {c : Cost N} {w : Weave N Badge}
    (h : Easel.Installation F c w) {d : Cell Badge} (p : d.G = ∅) (v : d.Fits F) :
    c.rank (w.v d) = c.rank (w.b.v d.A) ∧ c.cost (w.retain d) = c.rank (w.b.v d.A)
  lower {N : Ac.{0}} [Tensor N] {F : Badges} {c : Cost N} {w : Weave N Badge}
    (h : Easel.Installation F c w)
    {X : Badges} {b d : Cell Badge} {loss : ℝ}
    (j : Join ⟨X,∅⟩ b d) (v : d.Fits F)
    (g : ∀ v : Spigot (w.v b), v.Rotor c.rank → c.loss (w.gate X b v) ≤ loss) :
    c.rank (w.b.v X) - loss ≤ c.cost (w.retain d)
  single {N : Ac.{0}} [Tensor N] {F : Badges} {c : Cost N} {w : Weave N Badge}
    (h : Easel.Installation F c w)
    {a b d : Cell Badge} {tol : Option ℝ} {loss : ℝ}
    (j : Join a b d) (p : b.G = ∅) (v : d.Fits F)
    (s : Single c (w.b.mul a.A b.A d.A) tol loss) :
    Single c (w.mult a b d) tol (loss + c.loss (w.retain a))
  row {N : Ac.{0}} [Tensor N] {F : Badges} {c : Cost N} {w : Weave N Badge}
    (h : Easel.Installation F c w)
    {ι : Type} [Fintype ι] {a b : ι → Cell Badge} {d : Cell Badge}
    {n : ι → ℕ} {tol : Option ℝ} {loss : ℝ}
    (j : ∀ i, Join (a i) (b i) d) (p : ∀ i, (b i).G = ∅) (v : d.Fits F)
    (s : Row c (fun i => w.b.mul (a i).A (b i).A d.A) n tol loss) :
    Row c (fun i => w.mult (a i) (b i) d) n tol
      (loss + ∑ i, (n i : ℝ) * c.loss (w.retain (a i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
