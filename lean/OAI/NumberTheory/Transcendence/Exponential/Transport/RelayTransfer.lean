module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Center
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Score
import OAI.NumberTheory.Transcendence.Exponential.Transport.RelayForge
import OAI.NumberTheory.Transcendence.Exponential.Lift.Budget

/-!
# Relay conclusion: from drives to scores

For EP transport. This file finishes the core transfer using
`CenterSupply` and `NoPlay`. The protocol has
* reference decoding (Forge),
* terminal decoding (here),
* arithmetic bridges (Forge),
* norm, height and dimension budgets (here).

This is impossible when the number of copies guaranteed by
terminal decoding is too large compared with auxiliary
overhead and payload slack (`NoPlay`). The copies exponent and
the payload cost are both quadratic in relay side length,
with copies ahead by construction of the central grid. The
remaining overhead is linear.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix MatrixApprox PolyAction Lift Layout Groups Fintype
open scoped Kronecker

-- Nested state spaces over finite types.
set_option synthInstance.maxSize 1024

/-!
# Terminal decoding

At the terminal comparison tile-cluster localization combines with the
Heisenberg gauge: drive motion becomes trivial on the central register,
and the residuals are central shifts in the range of the terminal grid.
Together the gates decode into muxes.
-/

namespace Scale

variable {ℓ : Nat.Primes} {S : Scale ℓ}
variable {J : Type} {wt : J → ℕ} {a b : ℕ}

public lemma unit_inBox [DecidableEq J] (i : J) :
    S.InBox wt a (Pi.single i 1) := by
  intro j
  have : 1 ≤ S.s ^ a * S.M ^ wt j := mul_pos (pow_pos S.s_pos _) (pow_pos S.M_pos _)
  by_cases h : j = i
  · simpa [h] using this
  · simp [h]

public lemma InBox.through [Fintype J] (hj : card J ≤ S.s) {v : J → ℤ} (hv : S.InBox wt b v)
    {r : J → ℤ} {U : ℕ} (hr : ∀ j, (r j).natAbs * S.M ^ wt j ≤ S.s ^ a * U) :
    (r ⬝ᵥ v).natAbs ≤ S.s ^ (a+b+1) * U := by
  refine (Int.natAbs_sum_le ..).trans ?_
  have hh j : (r j * v j).natAbs ≤ S.s ^ b * (S.s ^ a * U) := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left _ (hv j)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hr j))
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hh j)).trans ?_
  rw [smul_eq_mul, Finset.card_univ]
  exact (Nat.mul_le_mul_right _ hj).trans (by rw [pow_succ, pow_add]; exact le_of_eq (by ring))

public lemma MatInBox.mulVec [Fintype J] {M : Matrix J J ℤ} (h : S.MatInBox wt a M)
    {v : J → ℤ} (hv : S.InBox wt b v) (hj : card J ≤ S.s) :
    S.InBox wt (a+b+1) (M *ᵥ v) := fun i => hv.through hj (h i)

end Scale

namespace Relay.Kit
variable (P : Kit)

/-! ## Tile size estimates

The tile side length along an auxiliary Y coordinate of weight w is
`s^(2c+5) * M^w`. Weighted boxes account for both the growth of a seed
and the tile transformation. Multiplying out to a central displacement
still leaves room below the level: the multiple used at an X command
is at most `width / M^d`.
-/

def side := 2 * P.c + 5

variable (x : P.Shear) (y : P.Seed)

lemma wt_pow (i : P.V) : P.S.M ^ P.wt i ≤ P.S.M ^ P.d :=
  Nat.pow_le_pow_right P.S.M_pos (P.weight i)

lemma fits_side (i : P.V) :
    P.S.s ^ P.side * P.S.M ^ P.wt i ≤ P.S.N := by
  refine (Nat.mul_le_mul_left _ (P.wt_pow i)).trans ?_
  rw [Scale.M, ← pow_mul, ← pow_add, Scale.N_eq]
  have h := P.level_gap
  unfold slack at h
  exact Nat.pow_le_pow_right P.S.s_pos (by unfold side; omega)

lemma base_fits (i : P.V) : P.S.s ^ P.c * P.S.M ^ P.wt i ≤ P.S.N :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right P.S.s_pos (show P.c ≤ P.side by
    unfold side; omega))).trans (P.fits_side i)

lemma g_le (a : P.cmd) (i j) : ((P.panel.g a).val i j).natAbs ≤ P.S.N :=
  (Nat.le_mul_of_pos_right _ (pow_pos P.S.M_pos _)).trans
    (((P.valid.box a).1 i j).trans (P.base_fits i))

lemma Yarg_col (j) : P.S.InBox P.wt P.c ((P.Yarg y).col j) := by
  intro i
  simp only [Yarg, col_apply, of_apply]
  split
  · exact y.fits i
  · simp

lemma Yarg_le (i j) : (P.Yarg y i j).natAbs ≤ P.S.N :=
  (P.Yarg_col y j i).trans (P.base_fits i)

lemma Xarg_entry (i j) :
    (P.Xarg x i j).natAbs * P.S.M ^ P.wt j ≤ P.S.s ^ 1 * P.S.width P.D := by
  obtain ⟨i,t⟩ := i
  simp only [Xarg, of_apply, pow_one]
  split
  · rw [Int.natAbs_mul, mul_comm x.q.natAbs, mul_assoc]
    exact Nat.mul_le_mul (P.large_pi ..)
      ((Nat.mul_le_mul_left _ (P.wt_pow j)).trans x.fits)
  · simp

lemma Xarg_le (i j) : (P.Xarg x i j).natAbs ≤ P.S.N := by
  refine (Nat.le_mul_of_pos_right _ (pow_pos P.S.M_pos _)).trans ((P.Xarg_entry x i j).trans ?_)
  rw [Scale.width, ← pow_add, Scale.N_eq]
  have h := P.level_gap
  unfold D slack at *
  exact Nat.pow_le_pow_right P.S.s_pos (by omega)

def ratio := ((P.S.s : ℝ) ^ 2)⁻¹

lemma ratio_ok {n : ℕ} (h : n ≤ P.S.s) : n * P.ratio ≤ P.η := by
  refine le_trans ?_ P.large_tol
  rw [ratio, sq, mul_inv, ← mul_assoc]
  exact mul_le_of_le_one_left (inv_nonneg.mpr P.s_pos.le)
    ((mul_inv_le_iff₀ P.s_pos).mpr (by rw [one_mul]; exact_mod_cast h))

lemma ratio_of_cube {v : ℤ} {a : ℕ} (h : v.natAbs * P.S.s ^ 3 ≤ a) :
    3 * |(v : ℝ)| ≤ P.ratio * a := by
  rw [ratio, le_inv_mul_iff₀ (pow_pos P.s_pos 2),
    ← Int.cast_abs, ← Int.natCast_natAbs]
  have hh : P.S.s ^ 2 * (3 * v.natAbs) ≤ a :=
    calc
      _ ≤ P.S.s ^ 2 * (P.S.s * v.natAbs) := by gcongr; exact le_trans (by decide) P.large
      _ = v.natAbs * P.S.s ^ 3 := by ring
      _ ≤ _ := h
  exact_mod_cast hh

variable (δ σ : GK P.K) (u : P.H → GL P.V ℤ)

def chart : P.L.Chart P.H where
  tile := u
  F := P.frame δ σ
  q i := P.S.s ^ P.side * P.S.M ^ P.wt i
  positive _ := mul_pos (pow_pos P.S.s_pos _) (pow_pos P.S.M_pos _)
  upper := P.fits_side

lemma chart_center (j) :
    (P.chart δ σ u).center j = P.panel.center u (P.aux δ σ) j := by
  rw [Chart.center, map_inv, Panel.center, mul_assoc]
  rfl

section
variable (hu : ∀ j, P.S.Box P.wt P.c (u j))
include hu

lemma yStep_le (k i j) :
    3 * |((P.chart δ σ u).yStep (P.Yarg y) k i j : ℝ)| ≤ P.ratio * (P.chart δ σ u).q i := by
  have hy : ((P.chart δ σ u).yStep (P.Yarg y) k i j).natAbs ≤
      P.S.s ^ (P.c + P.c + 1) * P.S.M ^ P.wt i :=
    (hu k).2.mulVec (P.Yarg_col y j) P.large_V i
  apply P.ratio_of_cube
  refine (Nat.mul_le_mul_right _ hy).trans ?_
  rw [mul_right_comm, ← pow_add]
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right P.S.s_pos (show _ ≤ P.side by unfold side; omega))

lemma xStep_mul_le (k) {v : P.V → ℤ} (hv : P.S.InBox P.wt P.side v) (i) :
    (((P.chart δ σ u).xStep (P.Xarg x) k *ᵥ v) i).natAbs ≤ P.S.s ^ (P.S.L - 3) := by
  have hg := (hu k).1.mulVec hv P.large_V
  rw [Chart.xStep, ← mulVec_mulVec]
  refine (hg.through P.large_V (P.Xarg_entry x i)).trans ?_
  rw [Scale.width, ← pow_add]
  have h := P.level_gap
  unfold D slack side at *
  exact Nat.pow_le_pow_right P.S.s_pos (by omega)

lemma xStep_le (k i j) :
    3 * |((P.chart δ σ u).xStep (P.Xarg x) k i j : ℝ)| ≤ P.ratio * P.S.N := by
  have h := P.xStep_mul_le x δ σ u hu k (Scale.unit_inBox j) i
  rw [mulVec_single_one, col_apply] at h
  apply P.ratio_of_cube
  refine (Nat.mul_le_mul_right _ h).trans ?_
  have hl : 3 ≤ P.S.L := (le_trans (by unfold slack; omega) P.level_gap)
  rw [Scale.N_eq, ← pow_add, Nat.sub_add_cancel hl]

lemma kick_le (s i j) :
    ((P.chart δ σ u).kick (P.Xarg x) s i j).natAbs ≤ P.S.s ^ (P.S.L - 1) := by
  have hv : P.S.InBox P.wt P.side (((P.chart δ σ u).lo s).col j) :=
    fun i => ((P.chart δ σ u).lo_lt s i j).le
  exact (P.xStep_mul_le x δ σ u hu s.2 hv i).trans (Nat.pow_le_pow_right P.S.s_pos (by omega))
end

/-! ## Mux readout -/

abbrev Labels (J D : Type) := P.Aux × (P.L.Cell → J) × (P.L.Cell → D)
abbrev Shell := P.L.Shell P.H

section
variable {J D : Type}

def reflow : (P.L.Model (J × D) × P.Shell) ≃ P.Labels J D where
  toFun := fun ((a,g), s) => ((a,s), Prod.fst ∘ g, Prod.snd ∘ g)
  invFun := fun ((a,s), j, d) => ((a, fun c => (j c, d c)), s)
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq J] [DecidableEq D]

lemma mux (M : Matrix (P.L.Model (J × D) × P.Shell) (P.L.Model (J × D) × P.Shell) ℂ)
    (w : P.Shell → P.Shell → (P.L.Cell → J) → ℂ)
    (h : ∀ t s b a, M (b,t) (a,s) = if b = a then w t s (Prod.fst ∘ a.2) else 0) :
    Mux (reindex P.reflow P.reflow M) := by
  rintro ⟨b,t⟩ j' ⟨a,s⟩ j
  refine ⟨if b = a ∧ j' = j then w t s j else 0, ?_, fun d' d => ?_⟩
  · split
    · rename_i h; exact fun _ => h.2
    · exact fun h => False.elim (h rfl)
  · change M ((b,fun c => (j' c, d' c)), t) ((a,fun c => (j c, d c)), s) = _
    rw [h, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, funext_iff, forall_and]
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩, fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

variable [Fintype J] [Fintype D]

/-- Localizes to a mux in the given basis. -/
def Local (g : Coord P.State (P.L.Model (J × D) × P.Shell) ℂ) (M : P.Gate ℂ) : Prop :=
  let g' := (g.reindex (.refl _) P.reflow).symm
  ∃ T, Near P.err P.third M T ∧ Mux (g'.change g' T)

omit [DecidableEq J] in
lemma local_of_rank {g : Coord P.State (P.L.Model (J × D) × P.Shell) ℂ}
    {M : P.Gate ℂ} {Z}
    (hr : RankErr P.limit (g.symm.change g.symm M) Z)
    (h : Mux (reindex P.reflow P.reflow Z)) : P.Local g M := by
  refine ⟨g.change g Z, ?_, ?_⟩
  · refine RankErr.near (e := P.limit) ?_ _
    rw [← RankErr.change_iff g.symm g.symm, Coord.symm_change_change]
    exact hr
  · rwa [P.decode_reindex, Coord.symm_change_change]

variable (β : P.ι → ℂ) (g : Coord P.L.Line (J × D) ℂ)

def basis := (P.chart δ σ u).basis (P.right δ σ β) (P.L.grid g)

lemma local_wire (M : P.Gate ℂ) (c : Matrix P.H P.H ℂ)
    (hc : ∀ j i, c j i ≠ 0 →
      P.panel.center u (P.aux δ σ) j = P.panel.center u (P.aux δ σ) i)
    (h : Near P.err P.third M
      ((P.right δ σ β).wire c (fun j i => u j * (u i)⁻¹))) :
    P.Local (P.basis δ σ u β g) M := by
  refine ⟨(P.right δ σ β).wire c (P.chart δ σ u).edge, h, ?_⟩
  have hc' j i (hne : c j i ≠ 0) : (P.chart δ σ u).center j = (P.chart δ σ u).center i := by
    rw [chart_center, chart_center]
    exact hc j i hne
  rw [P.decode_reindex, basis, Chart.decode_wire _ _ _ _ hc']
  refine P.mux _ (fun t s _ => if t.1 = s.1 then c t.2 s.2 else 0) (fun t s b a => ?_)
  by_cases h : b = a <;> simp [h]

variable (hu : ∀ j, P.S.Box P.wt P.c (u j))
include hu

lemma local_seed :
    P.Local (P.basis δ σ u β g) (P.seed y ℂ) := by
  rw [P.seed_right y δ σ β]
  have hr := (P.chart δ σ u).decode_Y (P.right δ σ β) (P.Yarg y) (P.L.grid g)
    (P.yStep_le y δ σ u hu)
  refine P.local_of_rank (hr.mono ((P.ratio_ok P.axes).trans P.η_le)) ?_
  refine P.mux _ (fun t s _ =>
    if t = P.L.permY (P.chart δ σ u).F (P.Yarg y) s then 1 else 0) (fun t s b a => ?_)
  by_cases h : b = a <;> simp [route_apply, one_apply, h]

lemma local_shear (hg : ∀ v : P.ι → ℤ, (∀ i, (v i).natAbs ≤ P.S.s ^ (P.S.L - 1)) →
    ∃ w : J → ℂ, RankErr P.μ
      (g.symm.change g.symm ((P.right δ σ β).step v)) (diagonal (w ∘ Prod.fst))) :
    P.Local (P.basis δ σ u β g) (P.shear x β) := by
  let C := P.chart δ σ u
  let S := P.right δ σ β
  let kick := C.kick (P.Xarg x)
  choose w hw using fun s c => hg (P.L.cell (kick s) c)
    (fun i => P.kick_le x δ σ u hu s (c.2, i) c.1)
  have hr := C.decode_X S (P.Xarg x) (P.L.grid g) (P.xStep_le x δ σ u hu)
    P.fee_nonneg (hw := fun s => S.decode_ZB g (kick s) P.μ (hw s))
  rw [P.shear_right x δ σ β]
  have he := add_le_add (P.ratio_ok P.large_x) P.fee_le
  rw [show P.η + (P.η + P.η) = 3 * P.η by ring] at he
  refine P.local_of_rank (hr.mono (he.trans P.tol)) ?_
  refine P.mux _ (fun t s j =>
    if t = S.permX C.F (P.Xarg x) s then ∏ c, w s c (j c) else 0) (fun t s b a => ?_)
  rw [route_apply]
  dsimp
  rw [onCells_diagonal, diagonal_apply]
  by_cases h : b = a <;> simp [h]
end

lemma terminal {G : P.Gates} (ht : TerminalOK P.v P.panel P.wt P.c P.η δ σ G)
    {β : P.ι → qbar} {T : ℕ}
    (hc : P.ctr.Terminal P.X δ σ (rightEmb σ ∘ β) T P.μ)
    (ha : card P.Aux ≤ P.S.s ^ P.e) :
    Score.Terminal P.S P.e (P.save T) P.t P.ε (rightEmb σ) (P.table G β) := by
  obtain ⟨J,D,_,_,_,_,g,hs,hg⟩ := hc
  obtain ⟨u,hu,h⟩ := P.terminal_wire ht β
  let β' := rightEmb σ ∘ β
  let b := P.basis δ σ u β' g
  refine ⟨P.Aux, P.L.Cell → J, P.L.Cell → D, inferInstance, inferInstance, inferInstance,
    inferInstance, b.reindex (.refl _) P.reflow, ha, ?_, ?_⟩
  · rw [card_fun, save, pow_mul]
    exact Nat.pow_le_pow_left hs _
  · change ∀ i, P.Local b ((P.table G β i).map (rightEmb σ))
    rintro (i|x|y)
    · obtain ⟨c,hc,hn⟩ := h i
      exact P.local_wire δ σ u β' g _ c hc hn
    · simp only [table, Sum.elim_inr, Sum.elim_inl, map_shear]
      refine P.local_shear x δ σ u β' g hu (fun v hv => ?_)
      rw [step_right]
      exact hg v hv
    · simp only [table, Sum.elim_inr, map_seed]
      exact P.local_seed y δ σ u β' g hu

end Relay.Kit

/-! # Costs and assembly -/

open Real (log exp)
open Filter Arith

namespace Relay.Kit
variable (P : Kit)

lemma aux_le : card P.Aux ≤ P.S.s ^ P.e := by
  have hd : P.S.deg + 1 ≤ P.S.s ^ P.S.B :=
    Nat.pow_lt_pow_right P.s2 (by have := P.acc_gap; omega)
  have hl := (Mon.card_le P.L.Axis P.S.deg).trans (Nat.pow_le_pow_left hd _)
  rw [card_prod, card_prod, card_XY]
  refine (Nat.mul_le_mul hl (Nat.mul_le_mul le_rfl P.valid.card)).trans ?_
  apply le_of_eq
  change _ * (P.S.N ^ _ * _) = _
  rw [Scale.N_eq]
  simp only [← pow_mul, ← pow_add, card_prod, e, overhead, L, card_fin]
  congr 1
  ring

/-! ## Budgets -/

variable {m n X : Type}

local notation "s" => (P.S.s : ℝ)

lemma int_bound {z : ℤ} (h : z.natAbs ≤ P.S.N) : |(z : ℝ)| ≤ exp (s^2) :=
  calc
    |(z : ℝ)| ≤ P.S.N := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast h
    _ ≤ exp s ^ P.S.s := by
      rw [P.S.N_eq, Nat.cast_pow]
      exact (pow_le_pow_right₀ P.s1 P.large_L).trans
        (pow_le_pow_left₀ P.s_pos.le (by linarith [Real.add_one_le_exp s]) _)
    _ = _ := by rw [← Real.exp_nat_mul, sq]

lemma small_imat {A : Matrix m n ℤ} (h : ∀ i j, (A i j).natAbs ≤ P.S.N) :
    MatSmall (s^2) (imat ℂ A) := by
  intro i j
  simpa [imat] using P.int_bound (h i j)

lemma height_imat {A : X → Matrix m n ℤ} (h : ∀ x i j, (A x i j).natAbs ≤ P.S.N) :
    MatHeight (s^2) (fun x => imat qbar (A x)) :=
  ⟨_, Emb.Budget.arch (by positivity),
    fun v x i j => v.abv_intCast_le (P.int_bound (h x i j))⟩

abbrev budget := s ^ (P.S.B - 2)

lemma fits {f : ℝ} (h : f ≤ s^2 + 4*s) :
    P.L.book.d * (log (card (P.L.book.σ ⊕ P.L.book.τ) + 1) + f) ≤ P.budget := by
  have hl : log (card (P.L.book.σ ⊕ P.L.book.τ) + 1) ≤ s := by
    apply (Real.log_le_self (by positivity)).trans
    rw [card_sum]
    exact_mod_cast P.large_axes
  have h10 : 10 ≤ s := by exact_mod_cast P.large
  have h3 : s + (s^2 + 4*s) ≤ s^3 := by
    nlinarith [mul_le_mul_of_nonneg_right h10 (sq_nonneg s)]
  rw [show P.L.book.d = P.S.s ^ P.S.a from rfl, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left ((add_le_add hl h).trans h3) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ P.s1 (by have := P.acc_gap; omega)

lemma fits2 : s^2 ≤ s^2 + 4*s := by simp

lemma fitsL : s + s^2 + log (card P.L.Lens) ≤ s^2 + 4*s := by
  have : log (card P.L.Lens) ≤ s :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast P.large_lens)
  linarith

lemma via_shear {K : Type} [Field K] (α : P.ι → K) (x : P.Shear) (i j) :
    P.L.book.Via (P.ribbon x α) (P.shear x α i j) := by
  apply via_rawX
  intro z p q
  simp only [padAll, pad, piKronecker_apply, basisMap_apply, Finset.prod_ite_zero,
    Finset.prod_const_one]
  split <;> simp

lemma small_ideal {α : P.ι → ℂ} (hα : ∀ i, ‖α i‖ ≤ exp s) (a : P.Cmd) :
    MatSmall P.budget (P.ideal α a) := by
  rcases a with (c|x|y)
  · have hg := ((P.large_P.mul (P.small_imat (P.g_le c))).mul P.large_inv)
    have hv := Real.log_natCast_nonneg (card P.V)
    refine (hg.viaAffine (by positivity)
      ((P.left α).via_refH (P.panel.g c) (P.panel.move c))).mono (P.fits ?_)
    have : log (card P.V) ≤ s :=
      (Real.log_le_self (by positivity)).trans (by exact_mod_cast P.large_V)
    linarith
  · have hr : MatSmall s (P.L.sense α) := by
      intro i j; simp [sense]; split <;> [exact hα _; simp [Real.exp_nonneg]]
    have := Real.log_natCast_nonneg (card P.L.Lens)
    exact ((hr.mul (P.small_imat (P.Xarg_le x))).viaAffine (by positivity)
      (P.via_shear α x)).mono (P.fits P.fitsL)
  · exact ((P.small_imat (P.Yarg_le y)).viaAffine (sq_nonneg _)
      (P.L.via_rawY _ _)).mono (P.fits P.fits2)

lemma height_shear {α : P.ι → qbar} (hα : affineHeight α ≤ s) :
    MatHeight P.budget (fun x => P.shear x α) := by
  have hr : MatHeight s (fun _ : P.Shear => P.L.sense α) := by
    refine ⟨_, (Emb.Budget.logsAff (Set.finite_range α)).mono hα, fun v _ i j => ?_⟩
    simp only [sense, of_apply]
    split
    · exact v.abv_le_exp_logsAff (Set.finite_range α) _
    · rw [map_zero]; exact Real.exp_nonneg _
  exact ((hr.mul (P.height_imat P.Xarg_le)).viaAffine (P.via_shear α)).mono (P.fits P.fitsL)

lemma height_seed : MatHeight P.budget (fun y => P.seed y qbar) :=
  ((P.height_imat P.Yarg_le).viaAffine (fun _ => P.L.via_rawY _ _)).mono (P.fits P.fits2)

lemma height_install {G : P.Gates} {a : ℝ}
    (h : ∀ i, SmallHeight a (G i)) :
    MatHeight (card P.cmd * a) (fun i => P.install (G i)) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply MatHeight.collect h
  intro i p q
  rw [install, inflate_apply, plusPages_apply]
  split_ifs
  · exact fun _ => ⟨i,(),_,_,rfl⟩
  all_goals simp

lemma height_table {G : P.Gates} {α : P.ι → qbar} {e : ℕ} (he : P.S.B ≤ e)
    (h : ∀ i, affineHeight (Function.uncurry (G i)) ≤ s ^ e)
    (hα : affineHeight α ≤ s) :
    tableHeight (P.table G α) ≤ s ^ (e+1) := by
  have hs : card P.cmd + 2 ≤ P.S.s := by
    apply le_trans _ P.large_L
    apply le_trans _ P.level_gap
    unfold slack
    have := P.valid.num
    omega
  have hb : P.budget ≤ s ^ e := pow_le_pow_right₀ P.s1 (by omega)
  apply MatHeight.affineHeight_le
  refine ((P.height_install (fun i => smallHeight_iff.mpr (h i))).sumElim
    ((P.height_shear hα).sumElim P.height_seed)).mono ?_
  rw [pow_succ']
  apply (add_le_add le_rfl (add_le_add hb hb)).trans
  rw [← two_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

/-! ## The protocol -/

lemma reference {G : P.Gates} (hr : RefOK P.v P.panel P.η G) {α : P.ι → qbar}
    (hc : P.ctr.Reference P.X (qbar.val ∘ α) P.μ)
    (hα : ∀ i, ‖qbar.val (α i)‖ ≤ exp s) :
    Score.Reference P.S P.L.Cell P.ι P.D P.e P.t P.ε (P.table G α) := by
  obtain ⟨g,hg,h⟩ := P.decode_reference _ hc
  refine ⟨_, P.near_ideal hr α, P.small_ideal hα, P.Aux, inferInstance, inferInstance,
    g, P.aux_le, hg, fun x => ?_⟩
  obtain ⟨w,hl,hw⟩ := h x
  refine ⟨w,hl,?_⟩
  rw [g.card]
  exact hw.low

lemma play {ρ : qbar →+* ℂ_[P.p]} {F F₀ : IntermediateField ℚ ℂ} (hf : P.K ≤ F) (hF : F₀ ≤ F)
    {G : P.Gates} {T : ℕ}
    (hg : GatesOK ρ P.v P.panel P.wt P.c P.η F₀ G)
    {α : P.ι → qbar} (hc : P.ctr.Reference P.X (qbar.val ∘ α) P.μ)
    (hα : ∀ i, ‖qbar.val (α i)‖ ≤ exp s) (ha : affineHeight α ≤ s)
    (hfix : ∀ δ : GK F, (δ : GQ) ∘ α = α)
    (happrox : ∀ r : ℝ, 0 < r → ∃ β : P.ι → qbar,
      affineHeight β ≤ s ∧ ‖ρ ∘ β - P.X.rowP ρ α‖ < r ∧
      ∀ δ σ : GK P.K, (δ : GQ) ∈ GK F → (σ : GQ) ∈ GK F →
        P.ctr.Terminal P.X δ σ (rightEmb σ ∘ β) T P.μ) :
    Play ρ P.S P.L.Cell P.ι P.D P.e (P.save T) P.t P.ε F := by
  refine ⟨P.State, P.Cmd, inferInstance, inferInstance, inferInstance, inferInstance,
    P.table G α, P.height_table (Nat.le_succ _) hg.ref.height ha,
    P.reference hg.ref hc hα, ?_⟩
  intro δ
  let i := Subgroup.inclusion (GK_antitone hf)
  obtain ⟨G',hb,ht⟩ := hg.passage (i δ) (GK_antitone hF δ.property)
  obtain ⟨r,hr,h⟩ := P.through_table ρ hb α (hfix δ)
  obtain ⟨β,ha',hβ,hc'⟩ := happrox r hr
  exact ⟨P.table G' β, P.gate, P.height_table (Nat.le_add_right ..) hb.height ha',
    h β hβ, fun σ => P.terminal (i δ) (i σ) (ht (i σ) (GK_antitone hF σ.property))
      (hc' _ _ δ.property σ.property) P.aux_le⟩

end Relay.Kit
open Relay

/-! ## Scale selection

Once the slack D and dimension n are given the copies exponent T
per cell can be fixed, greater than Dn. Degree exponent, accuracy
exponent, level all chosen successively large; then the relay side
length h; rank tolerance; fields; finally the growing base.
-/

private lemma choose_side (D n E bill : ℕ) :
    ∃ h : ℕ, D * (card (Fin h × Fin h) * n) + 3 * (E + h * bill) <
      (D*n + 1) * card (Fin h × Fin h) := by
  let h := 3 * (E + bill) + 1
  have hh : 0 < h := Nat.zero_lt_succ _
  have hl : 3 * (E + h * bill) < h*h :=
    calc
      _ ≤ 3 * (h*E + h*bill) := by gcongr; exact Nat.le_mul_of_pos_left _ hh
      _ = h * (3 * (E + bill)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hh
  refine ⟨h,?_⟩
  rw [card_prod, card_fin, mul_comm (h*h), ← mul_assoc, add_mul (D*n), one_mul]
  exact Nat.add_lt_add_left hl _

private lemma choose_tol (cells t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η μ : ℝ, 0 < η ∧ 0 < μ ∧ cells * μ ≤ η ∧ 3 * η ≤ ε / (t+1 : ℝ) := by
  let η := ε / (t+1 : ℝ) / 3
  refine ⟨η, η / (cells+1), by positivity, by positivity, ?_, by unfold η; linarith⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [show 0 < η by positivity]

public theorem Transfer.assemblyStep (centers : CenterSupply) (obstruction : NoPlay) :
    Transfer := by
  intro K _ p _ ρ ι _ _ _ X ready α sep C W inj rows F₁ _
  obtain ⟨F₂, nf₂, hk, fix, ht, approx⟩ := rows
  filter_upwards [ready] with ℓ hr
  by_contra fail
  obtain ⟨V, _, _, R, π, wt, d, projects, weight, c, drive⟩ := hr
  let D := slack c
  let T := D * card ι + 1
  obtain ⟨a, ha, drive⟩ := ((eventually_ge_atTop (T * card ι + 4)).and drive).exists
  obtain ⟨B, hB, drive⟩ := ((eventually_ge_atTop (a+10)).and drive).exists
  obtain ⟨L, hL, E, drive⟩ := ((eventually_ge_atTop
    (T + D + 2 * (B*d) + 1)).and drive).exists
  let bill := overhead B L (card ι) (card V)
  obtain ⟨h,hh⟩ := choose_side D (card ι) E bill
  let cells := card (Fin h × Fin h)
  have hsave : T * cells ≤ L * (cells * card ι) :=
    Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ card_pos)
  obtain ⟨ε, hε, never⟩ := obstruction p ρ ℓ (Fin h × Fin h) ι a B L D
    (E + h * bill) (T * cells) (by omega) (by unfold D slack; omega)
    (by omega) hsave hh
  let t := count cells (card ι) c
  obtain ⟨η, μ, hη, hμ, cell_rank, tol⟩ := choose_tol cells t ε hε
  have center := centers K p ι X _ C W inj sep ℓ T a B L
    (by omega) (by omega) (by omega) μ hμ
  have gap : D + 2 * (B*d) ≤ L := by omega
  obtain ⟨F₀, nf₀, works⟩ := drive _ (View.parallel R (Fin h)) η hη
  let F := F₀ ⊔ (F₁ ⊔ F₂)
  have f₁ : F₁ ≤ F := le_sup_left.trans le_sup_right
  have f₂ : F₂ ≤ F := le_sup_right.trans le_sup_right
  let S (k) : Scale ℓ := ⟨a,B,L,k⟩
  have grow : Tendsto (fun k => (S k).s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ℓ.2.one_lt
  have big (x) := grow.eventually (eventually_ge_atTop x)
  have real : Tendsto (fun k => ((S k).s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have big' (x) := real.eventually (eventually_ge_atTop x)
  have norm (z : ℂ) : ∀ᶠ k in atTop, ‖z‖ ≤ exp (S k).s :=
    (Real.tendsto_exp_atTop.comp real).eventually (eventually_ge_atTop _)
  have norm_mat (M : Matrix V V ℂ) : ∀ᶠ k in atTop, MatSmall (S k).s M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => norm _
  suffices ∀ᶠ _ : ℕ in atTop, False by exact this.exists.choose_spec
  filter_upwards [never t F, works, center,
    big 10, big L, big (card V), big (card (Fin h × ι)),
    big (card (Fin h × V) + cells + 1), big (card (V × Fin h × ι)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => big (π i j).natAbs)),
    norm_mat R.left.P.val, norm_mat R.left.P⁻¹.val,
    real.inv_tendsto_atTop.eventually (ge_mem_nhds hη),
    eventually_all.mpr (fun i => norm (qbar.val (α i))),
    big' (affineHeight α), big' ht] with k nope wk ctrk
      base level size lens axes xsize hpi mat₁ mat₂ enough nα aα high
  obtain ⟨H,cmd,_,_,_,_,panel,valid,excite,G,gates⟩ := wk
  obtain ⟨ctr,cm,refGrid,endGrid⟩ := ctrk
  have deg : ctr.m * (S k).s ^ 4 ≤ (S k).deg :=
    (Nat.mul_le_mul_right _ cm).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (S k).s_pos ha)
  let P := Kit.mk K p ℓ (S k) c d E h ι X V R wt weight π projects
    H cmd panel valid excite ctr deg hB gap
    base level size lens axes xsize hpi mat₁ mat₂ ε η μ cell_rank hμ tol enough
  apply nope
  refine P.play (T := T) (hk.trans f₂) le_sup_left gates refGrid nα aα
    (fun δ => fix ⟨_, GK_antitone f₂ δ.property⟩) (fun r hr => ?_)
  obtain ⟨β,hb,near,ker⟩ := approx r hr
  refine ⟨β,hb.trans high,near,fun δ σ hd hs => endGrid δ σ _ ?_ ?_⟩
  · exact fun transverse => fail ⟨δ,σ,GK_antitone f₁ hd,GK_antitone f₁ hs,transverse⟩
  · exact ker ⟨_, GK_antitone f₂ hs⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport
