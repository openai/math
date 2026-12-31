module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-! # Receiving wages a step earlier -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {V : Venue (orthant σ)}
  {p : b.Bounty V} {T : Tariff}

variable {W Z : Venue (orthant σ)} {q : b.Bounty W} {r : b.Bounty Z}
  {F : V.C ⟶ W.C} {G : W.C ⟶ Z.C} {u v : ℝ}

abbrev back (q : b.Bounty W) (F : V.C ⟶ W.C) (u : ℝ) : b.Bounty V :=
  ⟨fun x s => F.collect u (q.wage x s)⟩

theorem carries_back (q : b.Bounty W) (F : V.C ⟶ W.C) (u : ℝ) :
    Carries (q.back F u) q F u :=
  fun _ _ _ _ => rfl

theorem Carries.stable (c : Carries p q F u)
    (f : V.Passport W (.id _) u F) (qs : q.Stable T) :
    p.Stable T where
  funds a _ hy _ _ _ h := by
    rw [← c a (h.eligible hy)]
    exact (qs.funds a hy h).collect_quotes (f.quotes (by simpa [mem_ctube]))
  isCharge a _ hs := by
    rw [← c a hs]
    exact (qs.isCharge a hs).collect F u
  blend a _ _ _ _ hs ht hw e := by
    rw [← c a hs, ← c a ht, ← c a hw, qs.blend a hs ht hw e, map_add, map_smul]

theorem Carries.pays (c : Carries p q F u)
    (f : V.Passport W (.id _) u F) (qs : q.Pays T) :
    p.Pays T := by
  apply (c.stable f qs.toStable).pays
  intro _ _ _ _ d i j _ hs
  exact (c d (j.eligible hs)).symm.trans (c.delivers qs i j hs)

theorem Pays.back (qs : q.Pays T) (f : V.Passport W (.id _) u F) :
    (q.back F u).Pays T := (carries_back ..).pays f qs

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
