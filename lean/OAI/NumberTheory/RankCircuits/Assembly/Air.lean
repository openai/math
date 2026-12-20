module

public import OAI.NumberTheory.RankCircuits.Assembly.Deliver
public import OAI.NumberTheory.RankCircuits.Collision.Compass
public import OAI.NumberTheory.RankCircuits.EC.Cos

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Collision Window Classical

set_option synthInstance.maxSize 4096


variable {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ}
variable {r K : ℝ} {χ : Color} {G : Gear r}

def divert (h : S ⊆ T) (R : Tracks T θ) : Tracks S θ :=
  ⟨fun p i => R.rail p (h i)⟩

lemma Budget.divert {R : Tracks T θ} (b : Budget G R χ K) :
    Budget G (divert h R) χ K := by
  intro I E _ _ L l c
  have t : L.Legal T :=
    { l with prime := h l.prime, edges := fun a => ⟨h (l.edges a).1,(l.edges a).2⟩ }
  have e : L.reward (Assembly.divert h R) χ = L.reward R χ := by
    apply Finset.sum_congr rfl
    intro a _
    have s := (l.edges a).1
    rw [Strip.reward,Tracks.strip,dite_eq_left s,
      Strip.reward,Tracks.strip,dite_eq_left (h s)]
    rfl
  rw [Layout.Bound,e]
  exact b L t c

lemma Budgets.divert (b : Budgets T θ χ r) (h : S ⊆ T) :
    Budgets S θ χ r := by
  intro G
  obtain ⟨R,k,p,u,v⟩ := b G
  exact ⟨_,k,p,u.divert h,v.divert h⟩


def AirBudget (z : Archive) :=
  Budgets (airspace z) z.E.θ z.E.flip z.rankR

lemma AirBudget.tests {z : Archive} (b : AirBudget z)
    (r : ℕ) (hr : r = 0 ∨ r = z.E.r ∧ z.E.Untwisted)
    (T : Set Nat.Primes) (ht : Tᶜ.Finite) :
    ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S z.E.θ z.E.flip r := by
  refine ⟨airspace z ∩ T, Set.inter_subset_right, ?_, ?_⟩
  · have e : airspace z = (z.E.bad : Set Nat.Primes)ᶜ := rfl
    rw [e,Set.compl_inter,compl_compl]
    exact z.E.bad.finite_toSet.union ht
  · apply (Budgets.divert b Set.inter_subset_left).deliver z.rankR_pos
    rcases hr with zero | ⟨rfl,u⟩
    · exact Or.inl zero
    · right
      refine ⟨le_rfl,?_⟩
      funext p
      simp [clear, EC.Base.flip, show z.E.rad = 1 from u]

theorem sharp_air (z : Archive) (p : Nat.Primes) (hp : p ∉ z.E.bad) :
    Real.sin (z.E.θ p) ≠ 0 := by
  have t := (z.E.clean_good p hp).hasse_cos
  intro h
  have e := Real.sin_sq_add_cos_sq (z.E.θ p)
  rw [h] at e
  have c : Real.cos (z.E.θ p) = 1 ∨ Real.cos (z.E.θ p) = -1 :=
    (sq_eq_sq_iff_eq_or_eq_neg ..).mp (by linarith only [e])
  have i := p.prop.irrational_sqrt

  rcases c with c | c <;> rw [c] at t
  · exact i ⟨(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩
  · exact i ⟨-(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩
