module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dulling

/-! # Actually a projection in K -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space Filter

variable {k : Type} [Field k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] (j : ℕ)
  {X Y Z W : Node k}

def Comb (x y : X.K) :=
  ∀ᶠ s in atTop, sift p j (X := X) s x = y

variable {p j} {x y : X.K}

lemma Comb.pull (h : Comb p j x y) (u : Y.Map X) :
    Comb p j (u.kPull x) (u.kPull y) := by
  refine h.mono fun s e => ?_
  rw [← Map.kPull_sift,e]

lemma Comb.roof [WK.StackAPI k] (h : Comb p j x y) (r : Y.Roof X) :
    Comb p j (r.kPull x) (r.kPull y) := by
  refine (h.pull r.leg).mono fun s e => r.kEquiv.injective ?_
  change r.forget.kPull _ = r.forget.kPull _
  rw [Map.kPull_sift,r.kPull_spec,r.kPull_spec,e]

lemma Comb.conveys (h : Comb p j x y) : Conveys j x y := by
  intro _ u _ _ _ _ m
  obtain ⟨s,e⟩ := (h.pull u).exists
  rw [← e]
  exact m.sifted p _

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

variable (p j) in
def Neat (u : Y.Map X) (α : X.E) :=
  ∃ y, EO.charge y = u.pull (EO.part j α) ∧
    (∀ x, EO.part j (EO.charge x) = EO.part j α → Comb p j (u.kPull x) y) ∧
    (∀ x, EO.charge x = EO.part j α → u.kPull x = y)

variable (k p) in
def NeatLaw :=
  ∀ {X Y Z W : Node k} {u : Y.Map X} {h : u.Strict} {v : Z.Map Y} {g : v.Strict}
    {w : W.Map Z} {t : W.Map X}, EO.Calibrates u.map h → EO.Calibrates v.map g →
    (w.trans (v.trans u)).Agrees t → ∀ j α, Neat p j t α

variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [EAPI k] [WK.StackAPI k] [ChargeAPI k]

lemma Sifting.neatLaw (fr : Sifting k p) : NeatLaw k p := by
  intro X Y Z W u h v g w t a b e j α
  obtain ⟨y,dy⟩ : ∃ y, EO.charge y = u.pull (EO.part j α) := by
    rw [h.pull_eq]
    exact a.lift _
  refine ⟨w.kPull (v.kPull y), ?_, ?_⟩
  · rw [← e.pull_eq,Map.pull_trans,Map.pull_trans,← dy,Map.pull_charge,Map.pull_charge]
  have eq (x) (d : u.pull (EO.charge x) = u.pull (EO.part j α)) :
      t.kPull x = w.kPull (v.kPull y) := by
    have r : v.kPull (u.kPull x - y) = 0 :=
      b.kernel _ (by rw [map_sub,← Map.pull_charge,d,dy,sub_self])
    rw [map_sub,sub_eq_zero] at r
    rw [← e.kPull_eq,Map.kPull_trans,Map.kPull_trans,r]
  refine ⟨fun x d => (fr.projects j a x).mono fun s g => ?_, fun x d => eq x (by rw [d])⟩
  rw [← Map.kPull_sift]
  exact eq _ (g.trans (by rw [d]))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
