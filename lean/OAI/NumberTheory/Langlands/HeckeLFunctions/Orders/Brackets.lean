module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull

/-!
# Bracket availability

Before imposing symbol costs. Nonnegative profiles can be realized by ordinary
equations which satisfy both multiplier tests up to arbitrarily small error.
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {P : Type}
variable [AddCommGroup P] [Module ℝ P] [Lattice P]

/-- Uniformly on the site, realize this profile by ordinary equations. -/
def Bracketable (L : Orders D P) (p : P) : Prop :=
  ∃ (s : L.S) (e : P), 0 ≤ e ∧ L.Fits s p ∧ L.Fits s e ∧
    ∀ (X : D.Test) (ε : ℝ), 0 < ε →
      ∃ (x : X.base.unop) (u : (L.O s X)ˣ), L.inc s X x = u ∧
        L.Test s X 1 p (ε • e) u

def Brackets (L : Orders D P) : Prop :=
  ∀ p : P, 0 ≤ p → L.Bracketable p

variable {L : Orders D P} [L.Law] {p q : P}

lemma Bracketable.zero : L.Bracketable 0 :=
  ⟨⊥, 0, le_rfl, .zero, .zero, fun X ε _ => ⟨1, 1, map_one _,
    by rw [smul_zero]; exact .one⟩⟩

lemma Bracketable.add [IsOrderedAddMonoid P]
    (hp : L.Bracketable p) (hq : L.Bracketable q) :
    L.Bracketable (p + q) := by

  obtain ⟨s, e, he, pf, ef, bs⟩ := hp
  obtain ⟨t, d, hd, qf, df, bt⟩ := hq
  have hs : s ≤ s ⊔ t := le_sup_left
  have ht : t ≤ s ⊔ t := le_sup_right
  refine ⟨_, e + d, add_nonneg he hd, (pf.mono hs).add (qf.mono ht),
    (ef.mono hs).add (df.mono ht), fun X ε hε => ?_⟩
  obtain ⟨x, u, hx, hu⟩ := bs X ε hε
  obtain ⟨y, v, hy, hv⟩ := bt X ε hε
  rw [smul_add]
  refine ⟨x * y, _, ?_, (hu.res hs).mul (hv.res ht)⟩
  rw [map_mul, Units.val_mul]
  change _ = L.res hs X u * L.res ht X v
  rw [← hx, ← hy, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    L.inc_res, L.inc_res]

lemma Bracketable.sum [IsOrderedAddMonoid P] {ι : Type} (s : Finset ι) (p : ι → P)
    (hp : ∀ i ∈ s, L.Bracketable (p i)) : L.Bracketable (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => hp _ (Finset.mem_insert_of_mem hj)))


lemma Comparable.bracketable {E : Display k} {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
    {K : Orders E Q} {F : DisplayMap E D} {φ : P →ₗ[ℝ] Q}
    (h : L.Comparable K F φ) (hp : L.Bracketable p) :
    K.Bracketable (φ p) := by
  obtain ⟨s, e, he, pf, ef, bs⟩ := hp
  obtain ⟨t, a⟩ := h.transports s
  refine ⟨t, φ e, by simpa only [map_zero] using h.mono he,
    a.fit pf, a.fit ef, fun X ε hε => ?_⟩
  obtain ⟨x, u, hx, hu⟩ := bs (F.obj X) ε hε
  rw [← map_smul]
  refine ⟨x, _, ?_, a.test hu⟩
  change _ = a.map X u
  rw [← hx]
  exact ((Reg.res (a.patch X)).commutes x).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
