module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg

/-!
# Restriction of prices

We shrink or otherwise vary the aperture basis in a fixed geometry.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.ChartBook

open AG Lab
variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

/-- Second chart book restricts to first on active entries. -/
structure Restricts (b : A.ChartBook σ) (c : A.ChartBook τ)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) : Prop where
  nonneg {w} : 0 ≤ w → 0 ≤ rx g w
  lit {w} : 0 ≤ w → w ≠ 0 → rx g w ≠ 0
  active {x} : c.shelf.Active x → b.shelf.Active x
  price {x} : c.shelf.Active x → ∀ w, c.price x (rx g w) = b.price x w

namespace Restricts

variable {b : A.ChartBook σ} {c : A.ChartBook τ}
    {g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    (h : b.Restricts c g) {x : A.Rig} {hx : c.shelf.Active x}


def leg (hx : c.shelf.Active x) :
    (b.quote x (h.active hx)).Leg (c.quote x hx) Eq g where
  map := ⟨g,.id⟩
  base := rfl
  lit := fun _ => h.lit
  good := {
    nonneg := h.nonneg
    rational := id
    eff := id
    scalar := ⟨1,zero_lt_one,(one_smul ..).symm⟩
    apart := fun _ _ => id
    triv := by
      intro d w k _ t
      change (c.q x).Triv d (c.price x (rx g w) - x.farm.cl k)
      rw [h.price hx]
      exact t
    weak := by
      intro w d t
      change c.price x (rx g w) - x.farm.cl d ∈ x.farm.special.gd.weak
      rw [h.price hx]
      exact t }
  run := by rintro _ _ _ _ rfl; intros; rfl

variable {r : B.Call → A.Call → Prop}
    {f : (ρ → ℚ) →ₗ[ℚ] (σ → ℚ)}
    {p : B.Quote ρ}

lemma factor (j : p.Leg (c.quote x hx) r (g.comp f))
    (hf : ∀ ⦃w⦄, 0 ≤ w → 0 ≤ rx f w) :
    ∃ i : p.Leg (b.quote x (h.active hx)) r f,
      j.map = (h.leg hx).map.comp i.map ∧
      j.hom = (h.leg hx).hom.comp i.hom := by
  have wd (w) : j.map.wd w = rx g (rx f w) := by
    rw [Counter.Map.wd,j.base]
    exact congrArg (fun r => r.vec w) (Route.ofRat_comp g f)
  have eq (w) : c.price x (j.map.wd w) = b.price x (rx f w) := by rw [wd,h.price hx]

  let i : p.Leg (b.quote x (h.active hx)) r f := {
    map := ⟨f,j.map.fee⟩
    base := rfl
    lit := by
      intro w hw nn
      change rx f w ≠ 0
      intro e
      exact j.lit hw nn (by rw [wd,e,map_zero])
    good := {
      nonneg := fun hw => hf hw
      rational := j.good.rational
      eff := j.good.eff
      scalar := j.good.scalar
      apart := j.good.apart
      triv := by
        intro d w k ed t
        change (b.q x).Triv _ (b.price x (rx f w) - x.farm.cl (j.map.fee k))
        rw [← eq]
        exact j.good.triv ed t
      weak := by
        intro w d t
        change b.price x (rx f w) - x.farm.cl (j.map.fee d) ∈ x.farm.special.gd.weak
        rw [← eq]
        exact j.good.weak t }
    run := j.run }
  have e : j.map = (h.leg hx).map.comp i.map := Counter.Map.ext j.base rfl
  refine ⟨i,e,?_⟩
  unfold Quote.Leg.hom
  rw [← (h.leg hx).good.deskHom_comp i.good]
  congr 1


include h
lemma chain {a : B.ChartBook ρ}
    (hf : ∀ ⦃w⦄, 0 ≤ w → 0 ≤ rx f w)
    {μ ν ω z k}
    (u : a.FromBelow b r f z μ ν)
    (v : b.FromBelow c Eq g k ν ω) :
    a.FromBelow c r (g.comp f) (k*z) μ ω := by
  intro p y x hy hx i j s hs
  obtain ⟨m,-,e⟩ := h.factor j hf
  have v₁ := v (.refl _) (h.leg hx) (m.eligible hs)
  have t : (Quote.Leg.refl (b.quote x (h.active hx))).hom = .id _ :=
    Counter.Map.deskHom_id (h.active hx).healthy
  rw [t,Desk.Hom.script_id] at v₁
  rw [e,Desk.Hom.script_comp,v₁,u i m hs,mul_assoc]

end Restricts
end Ordnance.ChartBook
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
