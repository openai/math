module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet

/-! # Carrying wages through arrows at one shelf -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {V : Venue (orthant σ)}
  {p : b.Bounty V} {T : Tariff}

variable {W Z : Venue (orthant σ)} {q : b.Bounty W} {r : b.Bounty Z}
  {F : V.C ⟶ W.C} {G : W.C ⟶ Z.C} {u v : ℝ}

def Carries (p : b.Bounty V) (q : b.Bounty W) (F : V.C ⟶ W.C) (u : ℝ) : Prop :=
  ∀ ⦃x⦄, b.shelf.Active x → ∀ ⦃s⦄, (b.q x).dir.Eligible s →
    F.collect u (q.wage x s) = p.wage x s

theorem Pays.duet (h : p.Pays T) :
    Duet Eq LinearMap.id p p (· = ·) := by
  intro _ _ _ _ _ i j _ hs
  ext X
  exact (h.self X i j hs).trans (one_mul _)

theorem Stable.pays (h : p.Stable T)
    (d : Duet Eq LinearMap.id p p (· = ·)) :
    p.Pays T :=
  ⟨h, fun X => by
    intro _ _ _ _ _ i j _ hs
    rw [one_mul]
    exact congrFun (d i j hs) X⟩

theorem Delivers.carries (h : Delivers Eq LinearMap.id p q F u) : Carries p q F u := by
  intro x a s hs
  let i := Quote.Leg.refl (b.quote x a)
  have e : i.hom = .id _ := Counter.Map.deskHom_id a.healthy
  have := h i i hs
  erw [e, Desk.Hom.script_id] at this
  exact this

theorem Carries.delivers (c : Carries p q F u) (qs : q.Pays T) :
    Delivers Eq LinearMap.id p q F u := by
  intro _ _ _ a _ i j _ hs
  rw [qs.duet i j hs]
  exact c a (i.eligible hs)

theorem Stable.refl (h : p.Stable T) : Carries p p (𝟙 _) 1 :=
  fun _ a _ hs => (h.isCharge a hs).collect_id

theorem Stable.pays_self (h : p.Stable T)
    (c : Delivers Eq LinearMap.id p p (𝟙 _) 1) :
    p.Pays T := by
  apply h.pays
  intro _ _ _ _ d i j _ hs
  exact (h.refl d (j.eligible hs)).symm.trans (c i j hs)

theorem Carries.comp (c : Carries p q F u) (d : Carries q r G v)
    (rs : r.Stable T) :
    Carries p r (F ≫ G) (u * v) := by
  intro _ a _ hs
  rw [(rs.isCharge a hs).collect_comp, d a hs]
  exact c a hs

theorem Carries.inv [IsIso F] (c : Carries p q F u)
    (hu : u ≠ 0) (qs : q.Stable T) :
    Carries q p (inv F) u⁻¹ := by
  intro _ a _ hs
  rw [← c a hs]
  exact (qs.isCharge a hs).inv_collect _ hu

theorem Carries.calm (c : Carries p q F u) (qs : q.Calm) :
    p.Calm := by
  intro X
  constructor
  intro x a s t hs ht h
  have e : q.wage x s = q.wage x t := funext fun Y => (qs Y).cong a hs ht h
  change p.wage x s X = p.wage x t X
  rw [← c a hs, ← c a ht, e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
