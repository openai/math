module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleScreen

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

variable {R' : Roster} {T : Wall.Shape R'} {B : Ordnance T}
    {τ : Type} [Finite τ] {d : B.ChartBook τ}
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {k : ℝ}

namespace Matinee

/-- Watching matinees along a price transition (scaled; k is real).
The comparison data use any pair of geometric legs compatible with
the transition.
-/
def Pan (r : A.Call → B.Call → Prop) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (k : ℝ) (F : Matinee b) (G : ℕ → Matinee d) : Prop :=
  ∀ ⦃p : A.Quote σ⦄ ⦃X Y⦄ ⦃h : b.shelf.Active X⦄ ⦃g : d.shelf.Active Y⦄
    (i : p.Leg (b.quote X h) Eq LinearMap.id)
    (j : p.Leg (d.quote Y g) r f)
    ⦃s⦄, p.q.dir.Eligible s →
    Tendsto (fun n => watch (.ofRat f) ((G n).showAt Y (j.hom.script s))) UFrame.omega.f
      (𝓝 ((k : ℂ) • F.showAt X (i.hom.script s)))

lemma Pan.ask {F : Matinee b} {G : ℕ → Matinee d} (h : Pan r f k F G) (v : F.Valid)
    {i : A.Leaf σ} (a : i.Reached b) {Y} {g : d.shelf.Active Y}
    (j : i.val.Leg (d.quote Y g) r f) :
    Tendsto (fun n => watch (.ofRat f) ((G n).showAt Y (j.hom.script i.script))) UFrame.omega.f
      (𝓝 ((k : ℂ) • F.ask i)) := by
  obtain ⟨_,_,⟨l⟩⟩ := a
  rw [v.pays l]
  exact h l j i.eligible

lemma Pan.strengthen {F : Matinee b} {G : ℕ → Matinee d} (h : Pan r f k F G)
    {r'} (e : ∀ i j, r i j → r' i j) :
    Pan r' f k F G := by
  intro p X Y _ _ i j s v
  exact h i {j with run := fun a b r => j.run a b (e _ _ r) } v

end Matinee

namespace Wall.Ordnance.Offer.Screen

variable {T₀ : Wall.Shape R} {B₀ : Ordnance T₀} {d₀ : B₀.ChartBook τ}
    {q : Chord A σ B₀ τ} {F : Matinee b} {G : ℕ → Matinee d₀}

/-- A plate in joint prices read by arbitrary (allowed) legs collapses to
the earlier plate on bare objects. Includes all polynomial coefficients
in earlier directions. Applies in particular for any step weight,
reading via `Feature` when earlier input is in chamber geometry. -/
theorem pan {w : A.Offer σ} (p : w.Screen F) (C : Canvas A.D)
    (h : Matinee.Pan q.call q.width k F G)
    {P t l} (m : w.Menu P t l) {Y} {g : d₀.shelf.Active Y}
    (a : w.Serve P t l q d₀ g) (c) :
    Tendsto (fun n => watch (.ofRat q.width) (plate a c ((G n).showAt Y))) UFrame.omega.f
      (𝓝 ((k : ℂ) • p.image C (C.embark (P.step c)))) := by
  change Tendsto _ _ (𝓝 ((k : ℂ) • p.image C (C.inc (A.D.plaques.launch (P.step c)))))
  rw [p.asks C m,Finset.smul_sum]
  simp_rw [plate,map_sum,map_smul]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  rw [smul_comm (k : ℂ)]
  exact tendsto_const_nhds.smul (h.ask p.ok
    (p.valid.reach _ (m.coarse p.valid i.1)) (a i).leg)

end Wall.Ordnance.Offer.Screen
end OAI.NumberTheory.Langlands.LatticeModifications
