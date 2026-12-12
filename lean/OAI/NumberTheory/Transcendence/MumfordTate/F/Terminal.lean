module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.FracTools
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Frame
import OAI.NumberTheory.Transcendence.Compiler.Samples

/-!
# Terminal compression after transfer and stretch

The adapted ℓ-adic labels collapse modulo the wall *after stretch*.
Count the labels in that quotient; all fibers can be lifted in
bounded sets to translates of the rational wall. This property
persists through the second transfer.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Filter Module Compiler

section Count
variable {ℓ : Nat.Primes} {J : Type} [Fintype J]

private lemma count_scale {d m r : ℕ} (hd : 0 < d) (hr : r ≤ d*m) (a : ℕ) :
    ∀ᶠ N in atTop, ((ℓ.val : ℝ)^(N+a))^r ≤
      (scale ℓ d N : ℝ) ^ ((m : ℝ) + 1/2) := by
  have h : Tendsto (fun N => (scale ℓ d N : ℝ) ^ (1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_scale ℓ hd))
  filter_upwards [h.eventually (eventually_ge_atTop (((ℓ.val : ℝ)^a)^r))] with N hN
  have hp : (0 : ℝ) < scale ℓ d N := Nat.cast_pos.mpr (scale_pos ..)
  rw [pow_add, mul_pow, Real.rpow_add hp, Real.rpow_natCast]
  apply mul_le_mul _ hN (by positivity) (by positivity)
  simp only [scale, Nat.cast_pow]
  rw [← pow_mul ((ℓ.val : ℝ)^N)]
  exact pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast (ℓ.2.one_lt.le))) hr

/-- Count the fractional values on a bounded subset of a local vector space.
Use coordinates in a basis; the coordinate norm comparisons can be fixed
before varying N. -/
private lemma palette {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[ℓ] V]
    [FiniteDimensional ℚ_[ℓ] V] {d m : ℕ}
    (g : V →ₗ[ℚ_[ℓ]] (J → ℚ_[ℓ])) (hd : 0 < d) (hm : finrank ℚ_[ℓ] V ≤ d * m)
    (C : ℝ) :
    ∀ᶠ N in atTop, ∃ (G : Type) (_ : Fintype G) (z : G → J → QZ),
      (Fintype.card G : ℝ) ≤ (scale ℓ d N : ℝ) ^ ((m : ℝ) + 1/2) ∧
      ∀ x, ‖x‖ ≤ C * (ℓ.val : ℝ)^N → frac ℓ (g x) ∈ Set.range z := by
  let I := Fin (finrank ℚ_[ℓ] V)
  let e : V ≃ₗ[ℚ_[ℓ]] I → ℚ_[ℓ] := (finBasis ℚ_[ℓ] V).equivFun
  obtain ⟨B,-,hb⟩ := bound_loc (g ∘ₗ e.symm.toLinearMap)
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] B
  let f := c • e.toLinearMap
  obtain ⟨D,hD,H⟩ := f.toContinuousLinearMap.isBoundedLinearMap.bound
  have he : Function.FactorsThrough (fun x => frac ℓ (g x)) (fun x => frac ℓ (f x)) := by
    intro x y hxy
    rw [frac_eq, ← map_sub] at hxy ⊢
    change ‖c • e (x-y)‖ ≤ 1 at hxy
    rw [norm_smul] at hxy
    have h := (hb (e (x-y))).trans
      ((mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)).trans hxy)
    simpa using h
  obtain ⟨p,hp⟩ := (Function.factorsThrough_iff _).mp he
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (D*C)
    (show (1 : ℝ) < ℓ.val by exact_mod_cast ℓ.2.one_lt)
  filter_upwards [count_scale (ℓ := ℓ) hd hm a] with N hN
  let n := ℓ.val ^ (N+a)
  have : NeZero n := ⟨(pow_pos ℓ.2.pos _).ne'⟩
  refine ⟨I → ZMod n, inferInstance, fun y => p (QZ.ofZMod n ∘ y), ?_, ?_⟩
  · rw [Fintype.card_fun, ZMod.card]
    simpa only [n, I, Fintype.card_fin, Nat.cast_pow]
  intro x hx
  have ht : n • frac ℓ (f x) = 0 := by
    rw [frac_torsion, pow_add, mul_comm]
    refine (H x).trans ((mul_le_mul_of_nonneg_left hx hD.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha.le (by positivity)
  obtain ⟨u,hu⟩ := QZ.exists_ofZMod_vec ht
  exact ⟨u,(congrArg p hu).trans (congrFun hp x).symm⟩

end Count

private lemma terminal_palette {B J G I : Type} [Fintype B] [DecidableEq B]
    [Fintype J] [Fintype G] {k m : ℕ} {H : ℝ}
    {P : GL B ℂ} {u : I → B → QZ} {M : Matrix B J ℂ}
    (z : G → B → QZ) (hc : (Fintype.card G : ℝ) ≤ (k : ℝ) ^ ((m : ℝ)+1/2))
    (hk : 0 < k) (hH : 2 ≤ H)
    (hd : Fintype.card J + m < Fintype.card B)
    (hw : ∀ i, ∃ (j : G) (w : B → ℚ),
      QZ.mk ∘ w + z j = u i ∧ ‖w‖ + 1 ≤ H ∧
      P.val *ᵥ (algebraMap ℚ ℂ ∘ w) ∈ M.mulVecLin.range) :
    L.Terminal P H 0 k u M := by
  choose f w he hn hr using hw
  let c j := QZ.rep ∘ z j
  refine ⟨fun i => w i + c (f i), fun i b => L.IsLift.of_exact ?_ ?_, fun x => ?_⟩
  · exact (norm_add_le (w i b) (c (f i) b)).trans
      ((add_le_add (norm_le_pi_norm _ _) (QZ.norm_rep_lt_one _).le).trans (hn i))
  · change QZ.mk (_ + QZ.rep _) = _
    rw [map_add, QZ.mk_rep]
    exact congrFun (he i) b
  · refine ⟨Fintype.card J, by omega, Samples.covered_of_rank (fun _ => P⁻¹.val * M)
      (fun j => algebraMap ℚ ℂ ∘ c j) (fun _ => rank_le_card_width _) ?_ ?_⟩
    · refine hc.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (Nat.succ_le_of_lt hk)) ?_)
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hH
      rw [one_div] at h
      have : (Fintype.card J : ℝ) + m + 1 ≤ Fintype.card B := by exact_mod_cast hd
      linarith
    intro i
    obtain ⟨y,hy⟩ := hr i
    rw [mulVecLin_apply] at hy
    refine ⟨f i, y + x i, ?_⟩
    rw [L.samplePt, ← mulVec_mulVec, mulVec_add, hy, mulVec_add, mulVec_mulVec (algebraMap ℚ ℂ ∘ w i),
      Units.inv_mul, one_mulVec]
    rw [add_right_comm (algebraMap ℚ ℂ ∘ w i)]
    exact congrArg (· + _) (funext fun _ => Rat.cast_add ..)

namespace Frame

variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]

/-- Height charge needed to lift spatial relations through a rational wall. -/
@[expose] public def WallBudget (R : Frame T r ℚ) (s : ℕ) (H : ℝ) : Prop :=
  ∀ (ℓ : Nat.Primes) (x : T × Fin s → ℚ_[ℓ]),
    x ∈ (R.base (algebraMap ℚ ℚ_[ℓ])).wall s →
    ∃ w, Lift ℓ x w ∧ ‖w‖ + 1 ≤ H ∧
      (algebraMap ℚ ℂ ∘ w) ∈ (R.base (algebraMap ℚ ℂ)).wall s

open scoped Matrix.Norms.Operator in
public lemma wall_budget (R : Frame T r ℚ) (s : ℕ) :
    ∃ H₀, ∀ H : ℝ, H₀ ≤ H → R.WallBudget s H := by
  obtain ⟨b,B,-,hB⟩ := R.exists_wall s
  obtain ⟨c,hc,A,hA⟩ := clear_mat B
  let W := c • B
  have hW : W.mulVecLin.range = R.wall s := by
    rw [← hB]
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨c • v, (mulVec_smul B c v).trans (smul_mulVec ..).symm⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨c⁻¹ • v, ?_⟩
      rw [mulVecLin_apply, smul_mulVec, mulVec_smul, smul_inv_smul₀ hc]
      rfl
  refine ⟨‖W‖ + 1, ?_⟩
  intro H hH ℓ x hx
  rw [← wall_map _ hW] at hx
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨u,hl,hu⟩ := Lift.exists_lift v
  refine ⟨W *ᵥ u, hl.mat W A hA, (add_le_add_left ((linfty_opNorm_mulVec ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)) _).trans hH, ?_⟩
  rw [← wall_map _ hW]
  exact ⟨_, (funext ((algebraMap ℚ ℂ).map_mulVec W u)).symm⟩

end Frame
variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]

public abbrev loc (ℓ : Nat.Primes) : GL T ZHat →* GL T ℚ_[ℓ] :=
  GeneralLinearGroup.map (ZHat.localMap ℓ)

private lemma norm_loc {ℓ : Nat.Primes} (A : GL T ZHat) (x : T → ℚ_[ℓ]) :
    ‖(loc ℓ A).val *ᵥ x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (A.val i j ℓ).property).trans (norm_le_pi_norm x j)

namespace Frame

public abbrev pad (R : Frame T r ℚ) (ℓ : Nat.Primes) : Frame T r ℚ_[ℓ] :=
  R.base (algebraMap ℚ ℚ_[ℓ])

variable {R : Frame T r ℚ} {S : Frame T r ℂ}
variable {P : GL T ℂ} {Q : GL r ℂ}
variable {s w a : ℕ}
variable {W : Matrix (T × Fin s) (Fin w) ℂ}
variable {ℓ : Nat.Primes}

private lemma terminal_of_reset
    (hs : 0 < s)
    {I G : Type} [Fintype G] {m k : ℕ} {H : ℝ}
    (hcost : w + a + m < Fintype.card (T × Fin s)) (hk : 0 < k)
    (hb : R.WallBudget s H) (hH : 2 ≤ H)
    (hc : (R.base (algebraMap ℚ ℂ)).Passes S P Q)
    (hW : W.mulVecLin.range = S.wall s)
    (z : G → T × Fin s → QZ) (hg : (Fintype.card G : ℝ) ≤ (k : ℝ)^((m : ℝ)+1/2))
    (y : I → T × Fin s → ℚ_[ℓ]) (hy : ∀ i, (R.pad ℓ).Supported (y i))
    (hz : ∀ i, frac ℓ ((R.pad ℓ).reset s ((R.pad ℓ).readout (y i))) ∈ Set.range z)
    {τ : GL T ZHat} {Z : GL r ℚ_[ℓ]}
    (hτ : (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ τ) Z)
    (Y : Matrix (T × Fin s) (Fin a) ℂ) :
    L.Terminal (across s P) H 0 k
      (fun i => mv (across s τ).val (frac ℓ (y i))) (W.fromCols Y) := by
  apply terminal_palette (fun j => mv (across s τ).val (z j)) hg hk hH (by simpa using hcost)
  intro i
  have hw := (hy i).sub_reset hs
  obtain ⟨t,hl,ht,ht'⟩ := hb ℓ _ (hτ.mem_wall hw)
  obtain ⟨j,hj⟩ := hz i
  refine ⟨j,t,?_,ht,?_⟩
  · unfold Lift at hl
    rw [hj, ← eq_sub_iff_add_eq]
    rw [← mv_sub, ← map_sub, hl, ← map_across]
    exact (frac_of_mv ..)
  · obtain ⟨v,hv⟩ := (hW.ge (hc.mem_wall ht'))
    exact ⟨Sum.elim v 0, by
      rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
      exact hv⟩

open Polynomial

/-- Terminal bound for a whole family at each large scale.

`A` is the adelic action to stagger by. `B` its local action on the
subquotient. Terminal compression uses a saving of one dimension,
after accounting for both the common offset width and the palette
exponent. -/
public theorem terminal_fraction
    (hs : 0 < s)
    {m d : ℕ} {H : ℝ}
    (hcost : w + a + m < Fintype.card (T × Fin s)) (hd : 0 < d)
    (hb : R.WallBudget s H) (hH : 2 ≤ H)
    (hc : (R.base (algebraMap ℚ ℂ)).Passes S P Q)
    (hW : W.mulVecLin.range = S.wall s)
    {A : GL T ZHat} {B : GL r ℚ_[ℓ]}
    (hA : (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ A) B)
    {g : ℚ_[ℓ][X]} (hrank : (aeval ((R.pad ℓ).c * B.val) g).rank ≤ d*m)
    (C : ℝ) :
    ∀ᶠ N in atTop,
    ∀ (I : Type) (x : I → T × Fin s → ℚ_[ℓ])
      (_ : ∀ i, (R.pad ℓ).Adapted g (x i))
      (_ : ∀ i, ‖x i‖ ≤ C * (ℓ.val : ℝ)^N)
      (σ τ : GL T ZHat) (Z Z' : GL r ℚ_[ℓ])
      (_ : (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ σ) Z)
      (_ : (R.pad ℓ).Passes (R.pad ℓ) (loc ℓ τ) Z')
      (Y : Matrix (T × Fin s) (Fin a) ℂ),
      L.Terminal (across s P) H 0 (scale ℓ d N)
        (fun i => mv (across s τ).val (mv (stagger s A).val
          (mv (across s σ).val (frac ℓ (x i))))) (W.fromCols Y) := by
  obtain ⟨D,hD,h⟩ := bound_loc ((R.pad ℓ).readout (s := s))
  let V := (aeval ((R.pad ℓ).c * B.val) g).mulVecLin.range
  filter_upwards [palette ((R.pad ℓ).reset s ∘ₗ V.subtype) hd hrank (D*C)]
    with N hN I x hx hx' σ τ Z Z' hσ hτ Y
  obtain ⟨G, inst, z, hz, hpalette⟩ := hN
  let y i := (loc ℓ (stagger s A)).val *ᵥ (loc ℓ (across s σ)).val *ᵥ x i
  have hy (i) : (R.pad ℓ).Supported (y i) ∧ (R.pad ℓ).readout (y i) ∈ V := by
    dsimp only [y, loc]
    rw [map_stagger, map_across]
    exact (hx i).after hA hσ
  simp_rw [← frac_of_mv (across s σ).val, ← frac_of_mv (stagger s A).val]
  refine terminal_of_reset hs hcost (scale_pos ..) hb hH hc hW z hz
    y (fun i => (hy i).1) ?_ hτ Y
  intro i
  have hnorm := (norm_loc (stagger s A) _).trans
    ((norm_loc (across s σ) _).trans (hx' i))
  refine hpalette ⟨_,(hy i).2⟩ ?_
  rw [mul_assoc]
  exact (h (y i)).trans (mul_le_mul_of_nonneg_left hnorm hD.le)

end Frame
end OAI.NumberTheory.Transcendence.MumfordTate.F
