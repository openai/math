module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps

/-!
# Rechoosing an approximation's raw tensor
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open Pairing Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {L : Orders D P} {X : D.Test} {F : Panel K b X.base.unop} {m : Metering K}

structure Prices (m : Metering K) (b : Bunch K.G.Z n) : Prop where
  valid : m.Valid
  flat : IsFlatRing (K.A b)
  lift (x : K.TRaw b) (ε : ℝ) : ‖(m.marking b).mark x‖ < ε →
    ∃ d, Phi.LiftOf (K.total b) x d ∧
      ∀ p, (K.reading b p).beta m.perp |d| ≤ ε

variable {s : L.S} {x : K.TRaw b} {t : K.T n} {p ρ : P} {ε : ℝ} {d : Trop k (K.A b)}
variable [NeZero n] [Points.HeightAPI k] [L.Law] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

theorem rechoose (a : Aligns L X F m s ρ t p) (c : Prices m b) (he : 0 < ε)
    (hx : Close m t (ε/4) x) (hd : Phi.LiftOf (K.total b) x d) :
    ∃ (N : ℕ), ∃ u, 0 < N ∧ L.Test s X N p (ε • ρ) u ∧
      F.Slim m ((L.patch s).on X) (N * (3 * ε / 4))
        (Trop.map (incCut L X F s).hom (N • d) - Trop.prin k u) := by
  obtain ⟨E,h⟩ := a.approx₂ ε (ε/8) he (by positivity)
  obtain ⟨y,hy,w⟩ := h.writes
  have norm : ‖(m.marking b).mark (x-y)‖ < ε/2 := by
    have i := hx.add hy.neg
    rw [← sub_eq_add_neg x, add_neg_cancel, Close, map_zero, dist_zero_right] at i
    linarith
  obtain ⟨d',hd',low⟩ := c.lift _ _ norm
  let E' := Trop.map (incCut L X F s).hom d'
  have w' : Writes L X F s (x-y) 0 0 E' :=
    ⟨d',hd', by rw [show Trop.map _ d' - E' = 0 from sub_self _]; exact .zero⟩
  have g := w'.add w
  rw [sub_add_cancel, zero_add, zero_add] at g
  obtain ⟨N,n,u,test,eq⟩ := g.trace c.flat hd
  refine ⟨N,u,n,test,?_⟩
  rw [map_nsmul, ← eq, smul_sub, sub_sub_cancel]
  have l : F.Slim m _ (ε/2) E' := Panel.Slim.of_chart c.valid low
  have o := ((l.add h.slim).mono (by linarith : _ ≤ 3*ε/4)).smul (N : ℚ)
  rw [Nat.cast_smul_eq_nsmul] at o
  simpa using o

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
