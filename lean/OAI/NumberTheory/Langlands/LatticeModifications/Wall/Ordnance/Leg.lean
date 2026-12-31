module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote

/-! # Legs of quotes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance
open AG Lab
variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {r : A.Call → B.Call → Prop} {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

namespace Quote.Leg
variable {x : A.Quote σ} {y : B.Quote τ}

def refl (p : A.Quote σ) : p.Leg p Eq LinearMap.id where
  map := .id _
  base := rfl
  good := Counter.Map.good_id
  lit := Counter.Map.lit_id
  run := by rintro c _ _ _ rfl; intros; rfl

def thenEq (k : x.Leg y r f) {z} (j : y.Leg z Eq LinearMap.id) :
    x.Leg z r f where
  map := j.map.comp k.map
  base := by
    change j.map.base.comp k.map.base = _
    rw [j.base, k.base, LinearMap.id_comp]
  good := j.good.comp k.good
  lit := j.lit.comp k.lit k.good
  run := by
    intro c d hc hd cd D
    exact (j.run hd hd rfl _).trans (k.run hc hd cd D)

lemma hom_thenEq (k : x.Leg y r f) {z} (j : y.Leg z Eq LinearMap.id) :
    (k.thenEq j).hom = j.hom.comp k.hom :=
  j.good.deskHom_comp k.good y.healthy z.healthy

lemma pass (k : x.Leg y r f) : x.q.dir.Pass y.q.dir (Route.ofRat f) k.hom := by
  have p := k.good.pass x.healthy y.healthy
  rw [k.base] at p
  exact p

lemma eligible (k : x.Leg y r f) {s} (hs : x.q.dir.Eligible s) :
    y.q.dir.Eligible (k.hom.script s) := hs.pass k.pass

end Quote.Leg

namespace ChartBook

lemma FromBelow.compared {b : A.ChartBook σ} {c : B.ChartBook τ}
    {μ : b.Stamp} {ν : c.Stamp} {z : ℂ} (h : b.FromBelow c r f z μ ν) :
    b.Compared c r f z μ ν := by
  intro x y hx hy g hs hg s ok
  let k : (b.quote x hx).Leg (c.quote y hy) r f :=
    {map := g, base := hs.base, good := hg, lit := hs.lit, run := hs.run}
  have h₁ := h (.refl _) k ok
  have e : (Quote.Leg.refl (b.quote x hx)).hom = .id _ :=
    Counter.Map.deskHom_id hx.healthy
  erw [e, Desk.Hom.script_id] at h₁
  exact h₁

end ChartBook
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
