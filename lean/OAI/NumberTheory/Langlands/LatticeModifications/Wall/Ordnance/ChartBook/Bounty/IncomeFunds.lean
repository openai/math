module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State

/-! # Income is a charge with funds -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab AG WTProgram
variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ}
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

variable (st : State A d i j e)
include st

theorem Pays.income_isCharge (z)
    {V : Venue (orthant σ)} {T} {p : (A.alcove d).Bounty V}
    (h : p.Pays T) (v : V.Staffed) :
    IsCharge (C := V.C.triCat) (p.income i j e z) := by
  intro X Y Z t
  have u := st.linear 1 1 (h.trusted Y v) (h.trusted X v) (h.trusted Z v)
    (fun _ _ g => by rw [one_mul,one_mul]; exact h.isCharge g.1 g.2 t) z
  rw [one_mul,one_mul] at u
  exact u

theorem income_funds (z) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : (A.alcove d).Bounty V⦄,
    p.Pays T → V.Staffed →
      ∀ ⦃y r⦄, 0 < r → (∀ u, r ≤ y u) →
        V.Funds (ic y) (C / r ^ j) (p.income i j e z) := by
  obtain ⟨C,c,g⟩ := st.bound z T
  refine ⟨C,c,fun _ _ h v y r hr b X => ?_⟩
  rw [div_mul_eq_mul_div]
  have hp : (orthant σ).Pos y := fun u => hr.trans_le (b u)
  exact g (h.trusted X v) (h.affords X v hp.nn) hr b

theorem income_uniform (z) (T : Tariff) {y} (hy : (orthant σ).Pos y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : (A.alcove d).Bounty V⦄,
    p.Pays T → V.Staffed → V.Funds (ic y) C (p.income i j e z) := by
  obtain ⟨C,c,g⟩ := income_funds st z T
  obtain ⟨r,hr,b⟩ : ∃ r : ℝ, 0 < r ∧ ∀ u, r ≤ y u := by
    cases isEmpty_or_nonempty σ
    · exact ⟨1,one_pos,isEmptyElim⟩
    · obtain ⟨u,a⟩ := Finite.exists_min y
      exact ⟨_,hy u,a⟩
  exact ⟨_,div_nonneg c (pow_nonneg hr.le _), fun _ _ h v => g h v hr b⟩

theorem Pays.income_through (z) {y} (hy : (orthant σ).Pos y)
    {V : Venue (orthant σ)} {T} {p : (A.alcove d).Bounty V}
    (h : p.Pays T) (v : V.Staffed) :
    V.Through (ic y) (p.income i j e z) :=
  let ⟨_,_,a⟩ := income_uniform st z T hy
  (a h v).through (h.income_isCharge st z v)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
