module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Whistles.Whistle
public import OAI.NumberTheory.Langlands.BUPSlide
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic

/-!
# Acoustic move for a whistling performance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG

variable {ι : Type} {L : Lab ι} {G : Graph} {T : Bedplate L G}
    {A : Ac.{0}} [Tensor A] {w : A → ℝ}

lemma factor_access {V : L.Venue} {e : Performance V.C A}
    (h : ∀ a {z}, z ∈ L.tube →
      (V.P.price z).Factor (V.P.price z) (fun x => e.action x a) (w a)) (a) :
    L.Access V.P.price V.P.price (e.actor a) := by
  obtain ⟨z, hz⟩ := Scene.tube_nonempty L
  have f := h a hz
  rcases f.nonneg.eq_or_lt with g | g
  · erw [← g, Price.Factor.zero] at f
    exact Or.inr f
  · exact Or.inl ⟨_, fun _ hz => Price.Factor.mk_shows (h a hz) g⟩

lemma Scene.Acoustic.dslide [SealLaw] {B : Scene L} {V : L.Venue} {m : Seal.Mode}
    {e : Performance (B.sec m).C A} {k : B.seed.Carriage A}
    {t : Performance V.C A} {w' : A → ℝ} {r : ℝ} {θ : DMap (B.sec m).C V.C}
    (s : B.Acoustic m)
    (h : (B.bedplate m).Whistles w k e)
    (c : L.Clear m V.P.price)
    (f : ∀ a {z}, z ∈ L.tube →
      (V.P.price z).Factor (V.P.price z) (fun x => t.action x a) (w' a))
    (j : B.Runs m V.P.price r θ)
    (g : k.Rides ((B.gen m).post θ.h).trace t.action) :
    e.action.DSlide t.action θ :=
  s.move c e t (factor_access h.factor) (factor_access f) j
    (h.rides.tune (f := acFunctor θ.rep.h) g).some

end OAI.NumberTheory.Langlands.LatticeModifications
