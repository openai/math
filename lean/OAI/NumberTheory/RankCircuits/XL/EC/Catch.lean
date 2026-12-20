module

public import OAI.NumberTheory.RankCircuits.XL.EC.Grotto
public import OAI.NumberTheory.RankCircuits.XL.EC.Coral
public import OAI.NumberTheory.RankCircuits.XL.EC.Tide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef North Gal Squid
open Nat (Primes)
open scoped Matrix

namespace Catch

variable {p : Primes} {E : WeierstrassCurve ℚ} {V : GRep p}
  (t : Realization E V)

def basis (i : Fin 2) : Pt (spread E QB) := t.residue (Pi.single i 1)

lemma basis_ne (i) : basis t i ≠ 0 := by
  rw [basis,Ne, map_eq_zero_iff _ t.residue_injective]; simp

lemma basis_kill (i) : p.val • basis t i = 0 := t.residue_kill _

lemma distinct : (basis t 0).x ≠ (basis t 1).x := by
  rw [Ne,Pt.x_eq_iff (basis_ne t _) (basis_ne t _),basis,basis,← map_neg]
  rintro (h|h) <;> simpa using congrFun (t.residue_injective h) 0

/-- sends coordinate `i` to coordinate `j`. -/
def Hits (M : Mat (ZMod p)) (i j : Fin 2) := ∀ k ≠ j, M k i = 0

lemma stay {r : GRes p} (h : Axial r) : ∃ i, ∀ g, Hits (r.rho g) i i := by
  rcases h with h|h
  · refine ⟨1, fun g k n => ?_⟩
    fin_cases k
    exact h g
    contradiction
  · refine ⟨0, fun g k n => ?_⟩
    fin_cases k
    contradiction
    exact h g

lemma diagonal {M : Mat (ZMod p)} (h : Diag M) (i) : Hits M i i := by
  intro k n
  obtain ⟨_,_⟩ := h
  fin_cases i <;> fin_cases k <;> first | contradiction | assumption

lemma transfer {i j} {g : GQ} (h : Hits (V.bar.rho g) i j) :
    ∃ u : ZMod p, u ≠ 0 ∧
      Pt.act (g : QB →+* QB) (basis t i) = t.residue (u • Pi.single j 1) := by
  have e : Pt.act (g : QB →+* QB) (basis t i) =
      t.residue (V.bar.rho g j i • Pi.single j 1) := by
    rw [basis,t.residue_action,Matrix.mulVec_single_one]
    congr 1
    funext k
    rw [Pi.smul_apply]
    by_cases n : k = j
    · rw [n,Pi.single_eq_same,smul_eq_mul,mul_one]; rfl
    · rw [Pi.single_eq_of_ne n,smul_zero]; exact h k n
  refine ⟨_,fun z => basis_ne t i ?_,e⟩
  simpa [z] using e

lemma x_three {V : GRep p3} (t : Realization E V) {i j} {g : GQ}
    (h : Hits (V.bar.rho g) i j) :
    g (basis t i).x = (basis t j).x := by
  obtain ⟨u,n,e⟩ := transfer t h
  refine (Pt.x_act (g : QB →+* QB) (basis t i)).symm.trans ?_
  rw [e,basis]
  rcases sq_eq_one_iff.mp (z3sq u n) with rfl|rfl <;> simp

theorem three_cases [Ledge] [E.IsElliptic] [E.IsShortNF] (nc : ¬Clear p3 E) :
    Coral E ∨ ∃ x, psi E.a₄ E.a₆ x = 0 := by
  obtain ⟨V,⟨t⟩,fr,bad⟩ := rig (by decide) nc
  have fl (i) := flex (basis_ne t i) (basis_kill t i)
  by_cases ir : V.Irred
  · have fixed (g : GQ) :
        g ((basis t 0).x + (basis t 1).x) = ((basis t 0).x + (basis t 1).x) := by
      rw [map_add]
      rcases three fr bad ir g with d|⟨a,b⟩
      · rw [x_three t (diagonal d 0), x_three t (diagonal d 1)]
      · rw [x_three t (j := 1), x_three t (j := 0), add_comm]
        all_goals intro k n; fin_cases k <;> first | contradiction | assumption
    obtain ⟨s,e⟩ := rational fixed
    refine .inl ⟨s,Rat.cast_injective (α := QB) ?_⟩
    push_cast
    rw [e]
    simpa [spread] using coral (distinct t) (fl 0) (fl 1)
  · obtain ⟨i,h⟩ := stay (axial (by decide) fr ir)
    obtain ⟨x,e⟩ := rational fun g => x_three t (h g)
    refine .inr ⟨x,(Rat.castHom QB).injective ?_⟩
    rw [map_psi,map_zero,show (Rat.castHom QB) x = _ from e]
    exact fl i

lemma x_five {V : GRep p5} (t : Realization E V) {i} {g : GQ}
    (h : Hits (V.bar.rho g) i i) :
    let P := basis t i
    let x := P.x
    let z := (2 • P).x
    (g x = x ∧ g z = z) ∨ (g x = z ∧ g z = x) := by
  let P := basis t i
  let f := Pt.act (A := E) (g : QB →+* QB)
  have key : (f P = P ∨ f P = -P) ∨ (f P = 2 • P ∨ f P = -(2 • P)) := by
    obtain ⟨u,n,e⟩ := transfer t h
    have z : ∀ a : ZMod 5, a ≠ 0 → a=1 ∨ a= -1 ∨ a=2 ∨ a= -2 := by decide
    unfold P f
    rw [e]
    rcases z u n with h|h|h|h <;> simp [h,basis,two_smul]
  have ex (Q) : g Q.x = (f Q).x := (Pt.x_act (g : QB →+* QB) Q).symm
  have e := turn_twice (P := P) (basis_kill t i)
  dsimp only
  rw [ex,ex,map_nsmul]
  dsimp only [P] at key e
  rcases key with (k|k)|(k|k) <;> simp [k,e]

theorem five_golden [Ledge] [E.IsElliptic] [E.IsShortNF] (nc : ¬Clear p5 E) :
    Rich E.a₄ E.a₆ := by
  obtain ⟨V,⟨t⟩,fr,bad⟩ := rig (by decide) nc
  obtain ⟨i,h⟩ : ∃ i, ∀ g, amber g = 1 → Hits (V.bar.rho g) i i := by
    by_cases ir : V.Irred
    · exact ⟨0,fun _ e => diagonal (fivePos fr bad ir Grotto.amber_swap e) 0⟩
    · obtain ⟨i,h⟩ := stay (axial (by decide) fr ir)
      exact ⟨i,fun g _ => h g⟩
  have p := basis_ne t i
  have k : 5 • basis t i = 0 := basis_kill t i
  let x := (basis t i).x
  let z := (2 • basis t i).x
  have act (g) (w : amber g = 1) :
      (g x = x ∧ g z = z) ∨ (g x = z ∧ g z = x) :=
    x_five t (h g w)
  let f := Grotto.goldfield.subtype
  have u : Twice (f E.a₄) (f E.a₆) x z := by
    rw [map_ratCast,map_ratCast]
    exact twice_of_point p (turn_ne p k)
  have v : Twice (f E.a₄) (f E.a₆) z x := by
    rw [map_ratCast,map_ratCast]
    exact reverse_twice p k
  refine ⟨_,inferInstance,inferInstance,⟨Grotto.gold⟩,
    descendGyre f (whirl (turn_apart p k) u v) ?_ ?_⟩
  · refine ⟨⟨x+z, (Grotto.mem _).mpr fun g w => ?_⟩,rfl⟩
    rcases act g w with h|h <;> simp [h,add_comm]
  · refine ⟨⟨x*z, (Grotto.mem _).mpr fun g w => ?_⟩,rfl⟩
    rcases act g w with h|h <;> simp [h,mul_comm]

end Catch
