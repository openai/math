module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarryBack

/-! # Collected wages determine income -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab AG WTProgram
variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ}
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

variable (st : State A d i j e)
    {V : Venue (orthant σ)} {T : Tariff} {u : ℝ}
include st

section
variable {W : Venue (orthant σ)} {p : (A.alcove d).Bounty V}
    {q : (A.alcove d).Bounty W} {F : V.C ⟶ W.C}

theorem Carries.income (h : Carries p q F u) (z) {T'}
    (v : V.Staffed) (w : W.Staffed) (a : p.Pays T) (b : q.Pays T') :
    F.collect u (q.income i j e z) = p.income i j e z := by
  funext X
  have hp := a.trusted X v
  have g := st.linear u⁻¹ 0 hp (b.trusted (F.h.obj X) w) hp
    (fun _ _ s => by
      rw [zero_mul,add_zero,← Complex.ofReal_inv]
      exact congrFun (h s.1 s.2).symm X) z
  rw [zero_mul,add_zero,← Complex.ofReal_inv] at g
  exact g.symm

theorem Pays.income_back (b : q.Pays T) (f : V.Passport W (.id _) u F) (z)
    (v : V.Staffed) (w : W.Staffed) :
    (q.back F u).income i j e z = F.collect u (q.income i j e z) :=
  ((carries_back ..).income st z v w (b.back f) b).symm

end

variable {τ : Type} [Finite τ] {D : Dial S τ}
    {W : Venue (orthant τ)} {p : (A.alcove d).Bounty V}
    {q : (A.alcove D).Bounty W} {F : V.C ⟶ W.C}

theorem Delivers.income_includes (vd : D.Valid) {f} (hf : d.Includes D f)
    (h : Delivers Eq f p q F u) (hu : u ≠ 0) (z) {T'}
    (v : V.Staffed) (w : W.Staffed) (a : p.Pays T) (b : q.Pays T') :
    F.collect u (q.income i j e z) = p.income i j e z :=
  (F.collect_eq_iff_forall _ _ hu).mpr fun X =>
    st.includes D vd f hf u (a.trusted X v) (b.trusted _ w) (h.fromBelow hu X) z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
