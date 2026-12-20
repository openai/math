module

public import OAI.NumberTheory.ShaFiniteness.Twist.Field
public import OAI.NumberTheory.ShaFiniteness.Twist.Grid
public import OAI.NumberTheory.ShaFiniteness.Pad.API
public import OAI.NumberTheory.RankCircuits.EC.Parameter
public import OAI.NumberTheory.RankCircuits.EC.Good

/-!
# Inertia fixes prime-to-p division points at good primes

For a locally soluble twist, recenter at the local center first.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {E : Geo} {T : Twist E} {p : Nat.Primes} {e : Pad p} {g : AutC} {P : Pt}
  {m : ℕ} [Pads]

-- Compare Base.inertia_point.
lemma rho_inertia (good : E.Good p) (hP : P ∈ Defined E (padAlg e)) (hg : g ∈ inertia e) :
    E.rho (.fin e) (E.auto g P - P) < 1 := by
  obtain ⟨hx,hy⟩ := mem_defined.mp hP
  have eq : E.rho (.fin e) (E.auto g P) = 1 ↔ E.rho (.fin e) P = 1 := by
    have e1 : (World.fin e).v (g (E.T.x P)) = (World.fin e).v (E.T.x P) :=
      (fixes_padQ_of_inertia hg).pad_norm hx
    rw [Model.rho_eq_one, Model.rho_eq_one, E.auto_x, e1]
    simp
  by_cases h : E.rho (.fin e) P = 1
  · have b := E.xy_lower _ (eq.mpr h) h
    rw [good.unit, Real.sqrt_one, one_mul, E.auto_x, E.auto_y] at b
    obtain ⟨ix,iy⟩ := E.xy_int _ h
    exact b.trans_lt (max_lt (Pads.residue hg hx ix) (Pads.residue hg hy iy))
  · apply (E.rho_sub_rules _ _ _).1.trans_lt
    rw [show (World.fin e).loss 2 = 1 from rfl, one_mul]
    exact max_lt ((E.rho_le_one ..).lt_of_ne (mt eq.mp h)) ((E.rho_le_one ..).lt_of_ne h)

lemma auto_inertia (good : E.Good p) (prime : ¬ p.val ∣ m)
    (hP : P ∈ Algebraic E) (hg : g ∈ inertia e)
    (h : E.auto g P - P ∈ grid m) :
    E.auto g P = P := by
  rw [← sub_eq_zero]
  by_contra ne
  exact (rho_inertia good (Defined.mono (alg_le_padAlg _) hP) hg).ne
    (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr prime) h ne)

lemma unram_gridField [NeZero m] (good : E.Good p) (prime : ¬ p.val ∣ m) :
    Unram (gridField E m) p :=
  Pads.unram_iff_inertia.mpr fun _ g hg => fixes_gridField.mpr fun _ hp =>
    auto_inertia good prime (grid_algebraic _ _ hp) hg
      ((grid _).sub_mem ((E.auto_grid g).mpr hp) hp)

lemma Twist.rho_inertia (T : Twist E) (good : E.Good p) (hP : P ∈ Algebraic E) (hg : g ∈ inertia e) :
    E.rho (.fin e) (T.twist g P - P) < 1 := by
  have H := OAI.NumberTheory.ShaFiniteness.rho_inertia good ((OAI.NumberTheory.ShaFiniteness.Defined E _).sub_mem
    (OAI.NumberTheory.ShaFiniteness.Defined.mono (alg_le_padAlg e) hP) (T.ctr_mem_padAlg e)) hg
  rw [← T.sub_twist, T.defined_ctr e g (fixes_padQ_of_inertia hg),
    sub_sub_sub_cancel_right] at H
  exact H

lemma Twist.twist_inertia (good : E.Good p) (prime : ¬ p.val ∣ m)
    (hP : P ∈ Algebraic E) (hg : g ∈ inertia e)
    (h : T.twist g P - P ∈ grid m) :
    T.twist g P = P := by
  rw [← sub_eq_zero]
  by_contra ne
  exact (T.rho_inertia good hP hg).ne (E.rho_grid_unit _ ((World.v_nat_unit ..).mpr prime) h ne)

lemma Twist.Killed.coc_inertia (k : T.Killed m) (good : E.Good p) (prime : ¬ p.val ∣ m)
    (hg : g ∈ inertia e) :
    T.coc g = 0 := by
  rw [← T.twist_zero]
  exact Twist.twist_inertia good prime (Algebraic E).zero_mem hg
    (by simpa only [sub_zero,Twist.twist_zero,mem_grid] using k g)

end OAI.NumberTheory.ShaFiniteness
