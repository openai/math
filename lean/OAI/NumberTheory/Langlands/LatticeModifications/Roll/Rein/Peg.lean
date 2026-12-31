module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein

/-!
# Ratio cable

Seam for the EP-Anvil triangle comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll
open CategoryTheory DG Filter

variable {G H : Graph}
variable {A C T : Type} [SmallCategory A] [SmallCategory C] [SmallCategory T]
variable {S : Roll G T A} {R : Roll H T A}
variable {v : G.Obj → H.Obj} {r : H.Rep C}

namespace Rein

/--
Candidate ratios on live plates agree. Only a cofinal set is needed.
-/
def Concord (w : Rein S R v)
    {x y} (q : G.edge x x) (p : G.edge x y)
    (q' : H.edge (v x) (v x)) (p' : H.edge (v x) (v y)) (t : T) : Prop :=
  ∀ hx hy, ∃ f f',
    S.stroke q t ≫ f = S.stroke p t ∧
    R.stroke q' t ≫ f' = R.stroke p' t ∧
    f ≫ (w.iso y t hy).hom = (w.iso x t hx).hom ≫ f'

variable {w : Rein S R v}
variable {x y} {q : G.edge x x} {p : G.edge x y}
    {q' : H.edge (v x) (v x)} {p' : H.edge (v x) (v y)}

lemma Ride.ratio_eq {l : Filter T} (s : w.Ride r)
    (c : R.Crisp r l)
    (h : ∀ᶠ t in l, w.Concord q p q' p' t)
    [IsIso (s.map q)] [IsIso (r.map q')]
    {f g} (hf : s.map q ≫ f = s.map p) (hg : r.map q' ≫ g = r.map p') : f = g := by
  apply c.eq
  filter_upwards [h, c.high (v x), c.high (v y)] with t ht hx hy
  intro u
  obtain ⟨a,b,e₁,e₂,e⟩ := ht (w.live.mpr hx) (w.live.mpr hy)
  have H : w.cable q t hx hx ≫ b = w.cable p t hx hy := by
    simp only [cable, Category.assoc, ← e, ← e₁]
  have m : u.Has (s.map q ≫ f) hx hy (w.cable q t hx hx ≫ b) := by
    rw [hf,H]
    exact s.tuned p u hx hy
  have n : u.Has (r.map q' ≫ g) hx hy (R.stroke q' t ≫ b) := by
    rw [hg,e₂]
    exact u.natural p' hx hy
  exact (m.of_left (s.tuned q u hx hx)).eq (n.of_left (u.natural q' hx hx))

end Rein
end OAI.NumberTheory.Langlands.LatticeModifications.Roll
