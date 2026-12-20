module
public import OAI.NumberTheory.RankCircuits.Backpost.Carries

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Dynamo

set_option synthInstance.maxSize 4096

variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}

namespace Loss

/-- Prox solution at a particular input; doesn't require compactness. -/
def Response (L : Loss V) (x y : V.Pt) :=
  ∀ z, L y + y.d x ^ 2/2 ≤ L z + z.d x ^ 2/2

theorem response_envelope [A.BoxCompact] (L : Loss V) (x) :
    L.Response x (L.envelope.P x) := by
  intro z
  rw [← L.envelope_eq]
  exact L.envelope_le ..

namespace Response

variable {L : Loss V} {x y} (h : L.Response x y)
include h

theorem gap (z) :
    L y + y.d x ^ 2/2 + y.d z ^ 2/2 ≤ L z + z.d x ^ 2/2 := by
  have b : L.tariff.Best .unary (fun _ => x) y (L y) :=
    ⟨rfl, by rintro z _ rfl; simpa using h z⟩
  simpa using b.gap (show L.tariff.rate z (L z) from rfl)

theorem act (i : V.Aut) (e : ∀ z, L (i z) = L z) : L.Response (i x) (i y) := by
  intro z
  rw [show z = i (i⁻¹ z) by simp, i.d,i.d,e,e]
  exact h _

theorem ship {M : Loss W} {t : Tube V W} (k : t.Carries L M)
    {x'} (l : t.Link x x') :
    t.Link y (t.ship y) ∧ M.Response x' (t.ship y) := by
  have g := k.gap .unary (fun _ => l) y 0 (fun z => by simpa using h z)
  simp only [fid_diag,add_zero] at g
  exact ⟨t.link y (by cash [g (t.ship y)]),fun z => by cash [g z]⟩

variable (E : Envelope V)

private theorem drop (z) :
    L y + y.d x ^ 2/2 + (E.P x).d (E.P y) ^ 2/2 ≤
      L z + (E.D x - E.D y) + y.d x * z.d (E.P x) := by
  cash [h.gap z,E.gap y x,E.D_eq x,z.d_quad (E.P x) y x,z.d_comm y,(E.P x).d_comm (E.P y)]

variable (p : L (E.P y) ≤ L y)
include p

theorem plateau :
    (y.d x - (E.P x).d (E.P y))^2 ≤ 2 * (E.D x - E.D y) := by
  cash [h.drop E (E.P y),(E.P x).d_comm (E.P y)]

/-- **Pulse inequality**: projecting the input preserves a Moreau lower bound when
the projected-envelope cost is flat enough across the exact prox step. -/
theorem pulse {δ : g.R} (hn : 0 ≤ δ) (he : E.D x - E.D y ≤ δ ^ 2/2) (z) :
    L y + y.d x ^ 2/2 ≤ L z + z.d (E.P x) ^ 2/2 + δ ^ 2/2 + δ * y.d x := by
  have : y.d x - (E.P x).d (E.P y) ≤ δ := by cash [h.plateau E p]
  cash [h.drop E z,sq_nonneg (y.d x - z.d (E.P x)),sq_nonneg (y.d x - (E.P x).d (E.P y))]

end Response
end Loss
end OAI.NumberTheory.RankCircuits.Arena
