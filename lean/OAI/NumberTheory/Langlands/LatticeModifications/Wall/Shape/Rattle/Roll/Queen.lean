module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trundle

/-!
# Price read from the two projections

For the incidence map given by the port of a roll.
The price class is specified by the pullback rule. This determines
it uniquely (using groupoid descent!), so is adequate to show it
really is the projected price even though the right projection is
read with frames on the port.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
open AG

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : S.Rattle}
    {B : Ordnance r.dst} {m n : ℕ}

def Quote {M : Model (Layer.plain S 1) A.T} (p : r.Roll A M B m n)
    (u : S.Panel → ℝ) (v : r.dst.Panel → ℝ) (c : EPicR p.spool.special.gd) : Prop :=
  EPicR.pull p.berth c =
    EPicR.pull p.berth (p.spool.special.hrz u) +
      EPicR.pull p.arch.spMap ((B.trivial _).special.hrz v)

lemma Quote.unique {M : Model (Layer.plain S 1) A.T} {p : r.Roll A M B m n}
    {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ} {c d} (h : p.Quote u v c) (g : p.Quote u v d) :
    c = d :=
  restrict_detects p.arch.gate_surj _ (h.trans g.symm)

variable {f : r.Flame A} {p : r.Roll A f.M B m n}

lemma Fair.dual_price (h : p.Fair f) (hv : f.toHeat.Valid) (hb : A.Body)
    (u w : S.Panel → ℝ) :
    ∃ c, p.Quote u (w ∘ r.perm.symm) c ∧
      ∀ {L : Layer S} (X : A.Cell L) (hx : f.On X) (a : X.M.Map p.spool),
        a.layer.e = 1 → EPicR.pull a.special.gdMap c = X.farm.hrz u + f.right X hx w := by
  refine ⟨p.spool.special.hrz u + EPicR.pull p.back.special.gdMap (f.price w), ?_, ?_⟩
  · unfold Quote
    rw [map_add]
    exact congrArg _ (h.seam w)
  · intro L X hx a ha
    have e : (1 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast p.one_le
    rw [map_add, a.special.pull_hrz e]
    exact congrArg _ (Hdr.Seam.right (a := p.back) hv hb hx rfl a ha w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
