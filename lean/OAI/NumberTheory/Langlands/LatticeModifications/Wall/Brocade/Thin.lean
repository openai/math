module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Horizontal thinness criterion for marked moment transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

open Filter

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

/-- On the marker coupon, horizontal widths above the dimension k
of the marker center should multiply to zero. -/
def Thin (m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c : m.Seal A.D) (n : ℕ+) (u : S.Panel → σ → ℝ) (k : ℕ) : Prop :=
  ∀ U, A.D.Coin U → ∀ ls : List S.Panel, ls.length = k + 1 →
    ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∃ v : Q.E, m.Prices c n U X (Q.costs.eCost v) ∧
        Q.desk.ZeroOn [v] (ls.map (fun i => Q.desk.deriv (Q.hor (u i)))).prod

variable {m : Brocade S} {A : Ordnance S} {d : Dial S σ}
  {c : m.Seal A.D} {n : ℕ+} {u : S.Panel → σ → ℝ} {k : ℕ}

private lemma bundle {I T : Type*} [Finite I] {k : ℕ} {l : Filter T}
    {P : T → List I → Prop}
    (h : ∀ ls : List I, ls.length = k → ∀ᶠ t in l, P t ls) :
    ∀ᶠ t in l, ∀ ls : List I, ls.length = k → P t ls := by
  have : ∀ᶠ t in l, ∀ f : Fin k → I, P t (List.ofFn f) :=
    eventually_all.mpr fun _ => h _ (by simp)
  filter_upwards [this] with t ht ls e
  subst k; simpa using ht ls.get

lemma Thin.eventually (h : m.Thin A d c n u k)
    (ht : m.Trade A c n) {U} (hU : A.D.Coin U) :
    ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      Q.Healthy → ∀ v : Q.E, m.Prices c n U X (Q.costs.eCost v) →
        ∀ ls : List S.Panel, ls.length = k + 1 →
          Q.desk.ZeroOn [v] (ls.map (fun i => Q.desk.deriv (Q.hor (u i)))).prod := by
  filter_upwards [bundle (h _ hU)] with X hx
  intro Q health v hv ls e
  obtain ⟨w, hw, hw'⟩ := hx ls e
  rw [health.full.eCost_inj (ht.unique hv hw)]
  exact hw'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
