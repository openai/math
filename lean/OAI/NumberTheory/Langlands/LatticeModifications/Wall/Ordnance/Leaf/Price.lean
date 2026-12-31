module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer

/-!
# Pricing quoted instructions

A reached quote has a unique price relative to any trusted stamp.
No price is asserted except for quotes with eligible script. On a leaf,
choosing a leg (realizing the quote at an active rig) is harmless.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.Leaf
open AG Lab

variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ}
    {l l' : Leaf A σ}

/-- Reading of a leaf. -/
def price (l : Leaf A σ) (μ : b.Stamp) : ℂ :=
  Classical.epsilon fun z => ∃ (x : A.Rig) (h : b.shelf.Active x)
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id), μ x (i.hom.script l.script) = z

variable {μ : b.Stamp}

lemma Reached.priced (hl : l.Reached b) (μ : b.Stamp) :
    ∃ (x : A.Rig) (h : b.shelf.Active x)
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id), μ x (i.hom.script l.script) = l.price μ := by
  refine Classical.epsilon_spec (p := fun z => ∃ (x : A.Rig) (h : b.shelf.Active x)
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id), μ x (i.hom.script l.script) = z) ?_
  obtain ⟨x,h,⟨i⟩⟩ := hl
  exact ⟨_, x, h, i, rfl⟩

lemma Reached.price_external (hl : l.Reached b)
    {c : B.ChartBook τ} {ν : c.Stamp} {r : A.Call → B.Call → Prop} {f} {z : ℂ}
    (hm : b.FromBelow c r f z μ ν)
    {x} {h} (i : l.val.Leg (c.quote x h) r f) :
    ν x (i.hom.script l.script) = z * l.price μ := by
  obtain ⟨x',h',j,p⟩ := hl.priced μ
  rw [← p]; exact hm j i l.eligible

lemma price_eq (hμ : b.Trusted μ) {x} {h}
    (i : l.val.Leg (b.quote x h) Eq LinearMap.id) :
    l.price μ = μ x (i.hom.script l.script) := by
  have hl : l.Reached b := ⟨x,h,⟨i⟩⟩
  rw [hl.price_external hμ.selfBelow i, one_mul]

lemma Mix.price {c} {l''} (m : Mix b l l' c l'') (hμ : b.Trusted μ) :
    l.price μ = l'.price μ + c * l''.price μ := by
  obtain ⟨x,h,i,j,k,-,-,-,m⟩ := m
  rw [price_eq hμ i, price_eq hμ j, price_eq hμ k]
  exact hμ.blend h (i.eligible l.eligible) (j.eligible l'.eligible) (k.eligible l''.eligible) m

lemma Same.price (m : Same b l l') (hμ : b.Trusted μ) :
    l.price μ = l'.price μ := by
  obtain ⟨x,h,i,j,-,-,m⟩ := m
  rw [price_eq hμ i, price_eq hμ j]
  exact hμ.toValid.agree h (i.eligible l.eligible) (j.eligible l'.eligible) m

lemma Reached.price_bound (hl : l.Reached b)
    {T : Tariff} {y a} (ha : μ.Affords T y a) {t r}
    (cheap : l.val.q.dir.Cheap l.script t r (l.val.q.dir.old.vec y)) :
    ‖l.price μ‖ ≤ T.bill t r * a := by
  obtain ⟨x,h,i,p⟩ := hl.priced μ
  rw [← p]; apply ha.bound h
  have g := cheap.pass_old i.pass
  have e : rx LinearMap.id y = y := Counter.Map.wd_id (P := l.val.q) y
  simp [e] at g; exact g

end Ordnance.Leaf
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
