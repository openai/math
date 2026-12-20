module
public import OAI.NumberTheory.ShaFiniteness.Jets.Calibration
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
## Constructing the archimedean test kit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Jet Classical

variable {K : Amb} {E : Geo} {u : Param} {d j k : ℕ} {P : Pt}

namespace Packet

variable [NeZero d] {H : Packet E d j} (m : ℕ) [NeZero m]

lemma Based.test (h : H.Based K) (hp : P ∈ Defined E K) (x y : Leaf d j k) :
    H.test P m k x y ∈ K := by
  rw [Packet.test, Matrix.smul_apply, smul_eq_mul]
  exact mul_mem (pow_mem (natCast_mem _ _) _)
    (flat_mem (h.transfer ((Chart.based_scaled m hp).jet k)) x y)

lemma test_unit (h : H.Safe P) : IsUnit (H.test P m k) := by
  rw [test, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero j (NeZero.ne (m:ℂ)))).map _).mul
    ((H.transfer_unit h _).map _)

lemma test_one (H : Packet E d j) (P) (x y) :
    H.test P m 1 (x,0) (y,0) = (m:ℂ)^j * H.center P x y := by
  rw [test, Matrix.smul_apply, smul_eq_mul, flat_coeff, ite_eq_left le_rfl]
  simp only [show Jet.diff (0 : Fin 1) (0:Fin 1).val = 0 by exact Subsingleton.elim .., transfer_zero_coeff]

end Packet

namespace Caliber

variable [NumberField K] [IsGalois ℚ K] (c : Caliber E u) (A : Arena E u K)

private def family (P : Pt) (d j k : ℕ) : Matrix (Leaf d j k) (Leaf d j k) K :=
  if h : d ∣ u.D ∧ Dyad j then
    haveI : NeZero d := ⟨(Nat.pos_of_dvd_of_pos h.1 u.D_pos).ne'⟩
    copy K (((reference A h.1).packet h.2).test P c.m k)
  else 0

section

variable [NeZero d] (hd : d ∣ u.D) (hj : Dyad j)

private lemma copy_family (hp : P ∈ grid u.D) :
    Copy (c.family A P d j k) (((reference A hd).packet hj).test P c.m k) := by
  rw [family,dite_eq_left (And.intro hd hj)]
  exact copy_of_mem (((reference A hd).based hj).test c.m (A.grid_le hp))

include hd hj

private lemma rank (hp : P ∈ grid u.D) :
    (c.family A P d j k).rank = Fintype.card (Leaf d j k) := by
  rw [(c.copy_family A hd hj hp).rank]
  exact Matrix.rank_of_isUnit _ (Packet.test_unit c.m (((reference A hd).site_grid hp).safe hj))

private lemma integral (hp : P ∈ grid u.D) (x y : Leaf d j k) :
    IsIntegral ℤ (c.family A P d j k x y) := by
  apply integral_fin
  intro p e
  rw [c.copy_family A hd hj hp x y]
  exact c.fin_bound A hd hj hp e x y

private lemma tri (hp : P ∈ grid u.D) (x y : Leaf d j k)
    (hne : y.2 < x.2) : c.family A P d j k x y = 0 :=
  Subtype.ext ((c.copy_family A hd hj hp x y).trans (Packet.test_tri _ _ _ _ _ hne))

private lemma bound (hp : P ∈ grid u.D) (x y : Leaf d j k) (v : Arch K) :
    ‖v (c.family A P d j k x y)‖ ≤
      Real.exp (((j:ℝ) + y.2.val - x.2.val) * u.L^2) := by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [c.tri A hd hj hp x y h, map_zero,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨e,he⟩ := extendInfinite v
  rw [← he, c.copy_family A hd hj hp x y]
  exact (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (by money only [Fin.le_def.mp h]))

private lemma loc (hp : P ∈ grid u.D) {ι : Type} [Fintype ι]
    (a : ι ≃ Leaf d j k) (ε τ R) (h : LocParams u d j k ε τ R) :
    Localizes E u (fun i => (a i).1.1) P ε τ R
      ((c.family A P d j k).submatrix a a) :=
  Packet.localizes (((reference A hd).site_grid hp).safe hj).clear h hd hp c.m_bound
    c.slack (c.arch_coarse A hd hj hp) a _ (fun i l => c.copy_family A hd hj hp (a i) (a l))

end

private def single : Coord d j ≃ Leaf d j 1 where
  toFun i := (i,0)
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim ..)

/-- Cleared formal and torsion tests. -/
@[no_expose] def arch : ArchKit A where
  formal := c.family A 0
  tor d j t := (c.family A (A.iso t).val d j 1).submatrix single single
  formal_good d j _ hd hj k :=
    ⟨c.rank A hd hj (zero_mem _), c.integral A hd hj (zero_mem _),
      c.bound A hd hj (zero_mem _), c.tri A hd hj (zero_mem _),
      c.loc A hd hj (zero_mem _) (Equiv.refl _)⟩
  tor_good d j _ hd hj t := by
    have hp := (A.iso t).property
    refine ⟨?_, fun x y => c.integral A hd hj hp (single x) (single y), ?_,
      c.loc A hd hj hp single⟩
    · rw [Matrix.rank_submatrix, c.rank A hd hj hp, Fintype.card_congr single]
    · intro x y v
      have := c.bound A hd hj hp (single x) (single y) v
      rw [show (single x).2 = (single y).2 from rfl, add_sub_cancel_right] at this
      exact this

variable [NeZero d] (hd : d ∣ u.D) (hj : Dyad j)

lemma formal :
    Copy ((c.arch A).formal d j k) (((reference A hd).packet hj).test 0 c.m k) :=
  c.copy_family A hd hj (zero_mem _)

lemma tor (t : u.Γ) :
    Copy ((c.arch A).tor d j t)
      ((c.m:ℂ)^j • ((reference A hd).packet hj).center (A.iso t).val) :=
  fun x y => (c.copy_family A hd hj (A.iso t).property (single x) (single y)).trans
    (Packet.test_one _ _ _ x y)

end Caliber
end OAI.NumberTheory.ShaFiniteness.Jets
