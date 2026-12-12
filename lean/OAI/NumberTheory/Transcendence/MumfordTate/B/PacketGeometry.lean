module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketPartition
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTag
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketScreen
import OAI.NumberTheory.Transcendence.Compiler.Samples
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open L Compiler Samples Filter Matrix

/-! ## Triangular interpolation -/

variable {T U V : Type} [Fintype T] [Fintype U]

abbrev op (M : Matrix T U ℂ) :=
  ‖M.mulVecLin.toContinuousLinearMap‖

lemma matrix_bound (M : Matrix T U ℂ) {v : U → ℂ} {B : ℝ} (h : ‖v‖ ≤ B) :
    ‖M *ᵥ v‖ ≤ op M * B :=
  (M.mulVecLin.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma grid_interp (V : Type) [Fintype V] [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {z : Fin k → ℂ} (hz : Function.Injective z) (B : ℝ) :
    ∃ h, ∀ c : V → ℂ, (∀ i j, ‖c i + z j‖ ≤ B) →
      Resolves (k-1) h (fun f : V → Fin k => fun i => c i + z (f i)) := by
  obtain ⟨u, hu⟩ := Grid.exists_uniform_tame (fun _ : Unit => hz)
  refine ⟨_, fun c hc => resolves_grid (z := fun i j => c i + z j)
    (h := max B u) ?_ (by simpa)⟩
  exact fun i =>
    { nonneg := (hu ()).nonneg.trans (le_max_right _ _)
      norm_le j := (hc i j).trans ((le_max_left ..).trans ((le_add_of_nonneg_right
        zero_le_one).trans (Real.add_one_le_exp _)))
      sep j j' h := by
        rw [add_sub_add_left_eq_sub]
        exact le_trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right ..))) ((hu ()).sep j j' h) }

lemma grid_one {k : ℕ} (hk : 0 < k) {z : Fin k → ℂ} (hz : Function.Injective z) (B : ℝ) :
    ∃ h, ∀ c, (∀ j, ‖c + z j‖ ≤ B) →
      Resolves (k-1) h (fun j => fun _ : Unit => c + z j) := by
  obtain ⟨h, hh⟩ := grid_interp Unit hk hz B
  refine ⟨h, fun c hc => Resolves.of_comp (fun f : Unit → Fin k => f ()) ?_⟩
  exact hh (fun _ => c) (fun _ => hc)

variable [DecidableEq U]

lemma triangle {k : ℕ} (hk : 0 < k) {x y z : Fin k → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (M : Matrix (Axes U) T ℂ)
    (hcard : Fintype.card (Axes U) = Fintype.card T) (B : ℝ) :
    ∃ h, ∀ (w : Fin k × Grid U k → T → ℂ)
      (c : Fin k → ℂ) (t : Fin k → U → ℂ),
      (∀ n, ‖w n‖ ≤ B) →
      (∀ j i g, M *ᵥ w (j,i,g) = Sum.elim (fun _ => x i)
        (Sum.elim (fun _ => c i + y j) (fun u => t j u + z (g u)))) →
      Resolves (k-1) h w := by
  let C := op M * B
  obtain ⟨h₁, hh₁⟩ := grid_one hk hx C
  obtain ⟨h₂, hh₂⟩ := grid_one hk hy C
  obtain ⟨h₃, hh₃⟩ := grid_interp U hk hz C
  specialize hh₁ 0
  simp only [zero_add] at hh₁
  let e := Fintype.equivOfCardEq hcard
  let N := M.submatrix e.symm id
  obtain ⟨D,hD⟩ := (Set.finite_range fun ij : T × T => ‖N ij.1 ij.2‖).bddAbove
  have hD' (i j) : ‖N i j‖ ≤ Real.exp (max 0 D) :=
    calc
      _ ≤ D := hD ⟨(i,j),rfl⟩
      _ ≤ max 0 D := le_max_right ..
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine ⟨_, fun w c t hw he => Resolves.of_affine N 0 (h := h₁+(h₂+h₃))
    ?_ (le_max_left ..) hD' (by simp [Real.exp_nonneg])⟩
  simp only [add_zero]
  suffices Resolves (k-1) (h₁+(h₂+h₃)) (fun i => M *ᵥ w i) from this.reindex e
  apply Resolves.of_comp (fun i : Fin k × Fin k × (U → Fin k) => (i.2.1,i.1,i.2.2))
  simp only [Function.comp_def, he]
  have hb j i g a := (norm_le_pi_norm _ a).trans (matrix_bound M (hw (j,i,g)))
  simp only [he] at hb
  refine (hh₁ (fun i => hb i i (fun _ => i) disRow)).prod
    (V := fun i (j : Grid U k) => Sum.elim (fun _ : Unit => c i + y j.1) (fun u => t j.1 u + z (j.2 u))) ?_
  intro i
  refine (hh₂ (c i) (fun j => hb j i (fun _ => i) refRow)).prod
    (V := fun j (g : U → Fin k) u => t j u + z (g u)) ?_
  exact fun j => hh₃ (t j) (fun u l => hb j i (fun _ => l) (freeRow u))

/-! ## Decoding -/

variable [DecidableEq T]
variable {F : Type} [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] {m r : ℕ}

public section

namespace Screen

variable (S : Screen T U) (C : Core T F)

/-- Projected period matrix. -/
@[expose] def period : Matrix (Axes U) T ℂ :=
  S.Q ℂ * C.P.val

/-- Betti vector whose readings are `z` and `α z`. -/
@[expose] def Ray (α z : ℂ) (d : T → ℂ) : Prop :=
  S.period C refRow ⬝ᵥ d = z ∧ S.period C disRow ⬝ᵥ d = α * z

/-- The lifts of a tag read in proportion to the frequency; we will find
the requisite evenly spaced batches in the frequency map. -/
@[expose] def Band (α A : ℂ) (t : Tag C p m) (f : C.Sheet t.A → ℚ) : Prop :=
  ∀ s, S.Ray C α (A * f s) (fun i => t.d s i)

end Screen
end

namespace Screen

variable (S : Screen T U) (C : Core T F)

/-- Discrepancy functional. -/
def delta (α : ℂ) : T → ℂ :=
  S.period C disRow - α • S.period C refRow

lemma delta_dot (α : ℂ) (d) :
    S.delta C α ⬝ᵥ d =
      (S.period C *ᵥ d) disRow - α * (S.period C *ᵥ d) refRow := by
  rw [delta, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

lemma delta_ne (α : ℂ) : S.delta C α ≠ 0 := by
  let d : T → ℂ := C.P⁻¹.val *ᵥ (S.E ℂ *ᵥ Pi.single disRow 1)
  have hd : S.period C *ᵥ d = Pi.single disRow 1 := by
    dsimp [period,d]
    rw [← mulVec_mulVec, mulVec_mulVec _ C.P.val]
    rw [show C.P.val * C.P⁻¹.val = 1 by simp, one_mulVec, mulVec_mulVec,
      S.QE, one_mulVec]
  intro hz
  have := S.delta_dot C α d
  rw [hz, hd] at this
  simp [refRow, disRow] at this

/-- Decoding matrix after replacing disagreeing row. -/
def change (α : ℂ) : Matrix (Axes U) T ℂ :=
  Matrix.of (Sum.elim (fun _ => S.delta C α) (fun i => S.period C (.inr i)))

lemma change_node {d : T → ℚ} {α z : ℂ}
    (h : S.Ray C α z (fun i => d i)) (r : ℕ) (u v : ℚ) (σ : ℂ) {k : ℕ} (g : Grid U k) :
    S.change C α *ᵥ samplePt C.P d ((S.warp r).grid k (S.bias u v) σ g) =
      Sum.elim
        (fun _ => -(σ^r * ((v:ℂ) - u * α)) * (g.1.val:ℂ)^r)
        (Sum.elim
          (fun _ => z - (σ * g.1.val)^r * u)
          (fun i => (S.period C *ᵥ (fun i => (d i : ℂ))) (freeRow i) + (g.2 i).val)) := by
  have hd := h
  change (S.period C *ᵥ (fun i => (d i : ℂ))) refRow = z ∧
    (S.period C *ᵥ (fun i => (d i : ℂ))) disRow = α * z at hd
  have hinv : S.period C * C.P⁻¹.val = S.Q ℂ := by
    rw [period, Matrix.mul_assoc]
    simp
  funext i
  rcases i with (_ | (_ | i))
  · change S.delta C α ⬝ᵥ _ = _
    rw [delta_dot, samplePt, mulVec_add, mulVec_mulVec, hinv, Warp.grid, S.warp_read,
      Pi.add_apply, Pi.add_apply, hd.1, hd.2]
    simp [disRow, refRow]
    ring
  · change (S.period C *ᵥ _) refRow = _
    rw [samplePt, mulVec_add, mulVec_mulVec, hinv, Warp.grid, S.warp_read, Pi.add_apply, hd.1]
    simp [refRow, sub_eq_add_neg]
  · change (S.period C *ᵥ _) (freeRow i) = _
    rw [samplePt, mulVec_add, mulVec_mulVec, hinv, Warp.grid, S.warp_read]
    rfl

public lemma bias_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : ℚ), ‖S.bias u v‖ ≤ K * (‖(u:ℂ)‖ + ‖(v:ℂ)‖) := by
  obtain ⟨K,hK⟩ := (Set.finite_range fun ij : T × Axes U => ‖S.e ij.1 ij.2‖).bddAbove
  refine ⟨max 0 K, le_max_left .., fun u v => (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun i => ?_⟩
  rw [bias, norm_neg]
  exact (norm_add_le ..).trans (by
    rw [norm_mul, norm_mul, mul_add]
    simp only [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    gcongr
    · exact (hK ⟨(i,refRow),rfl⟩).trans (le_max_right ..)
    · exact (hK ⟨(i,disRow),rfl⟩).trans (le_max_right ..))

variable {c : ℤ_[p]} {α : ℂ} {D : ℝ}

public lemma bias_den (d : Offset c α D m) (i) :
    ∃ z : ℤ, (p:ℚ)^m * S.bias d.u d.v i = z := by
  obtain ⟨x,hx⟩ := S.integral i refRow
  obtain ⟨y,hy⟩ := S.integral i disRow
  refine ⟨-(x * d.x + y * d.y), ?_⟩
  rw [bias]
  push_cast
  rw [hx, hy, ← d.den_u, ← d.den_v]
  ring

public lemma bias_tiny :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m} (d : Offset c α D m),
      ‖S.bias d.u d.v‖ ≤ K * Real.exp (-(m:ℝ)/4) := by
  obtain ⟨K,hK,h⟩ := S.bias_bound
  refine ⟨K*2, by positivity, fun d => (h ..).trans ?_⟩
  rw [mul_assoc, two_mul]
  gcongr
  · exact d.tiny_u
  · exact d.tiny_v

lemma amplified (hr : 0 < r) :
    ∃ K : ℝ, ∀ {m} (d : Offset c α D m), ∃ σ : ℂ,
      σ ≠ 0 ∧ ‖σ‖^r * ‖S.bias d.u d.v‖ ≤ K ∧
      -(σ^r * ((d.v:ℂ) - d.u * α)) = 1 := by
  obtain ⟨J,hJ,h⟩ := S.bias_bound
  refine ⟨J * (D + (1 + D*‖α‖)), fun {m} d => ?_⟩
  let e := ((d.v:ℂ) - d.u * α)
  have hu : ‖(d.u:ℂ)‖ ≤ D * ‖e‖ := d.trans
  have he : e ≠ 0 := fun he =>
    (norm_pos_iff.mpr (by exact_mod_cast d.ne : (d.u:ℂ) ≠ 0)).not_ge (by simpa [he] using hu)
  have hv : ‖(d.v:ℂ)‖ ≤ (1 + D*‖α‖) * ‖e‖ := calc
    _ = ‖e + d.u * α‖ := by rw [sub_add_cancel]
    _ ≤ ‖e‖ + ‖(d.u:ℂ)‖*‖α‖ := by rw [← norm_mul]; exact norm_add_le ..
    _ ≤ ‖e‖ + D*‖e‖*‖α‖ := by gcongr
    _ = _ := by ring
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-e⁻¹) hr
  have hσ0 : σ ≠ 0 := by
    intro he'
    exact neg_ne_zero.mpr (inv_ne_zero he) (by rw [← hσ, he', zero_pow hr.ne'])
  refine ⟨σ,hσ0,?_,by rw [hσ, neg_mul, neg_neg, inv_mul_cancel₀ he]⟩
  rw [← norm_pow, hσ, norm_neg, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he),
    mul_comm ‖e‖, mul_assoc, add_mul]
  exact (h ..).trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) hJ)

omit [DecidableEq T] in
lemma vec_norm_cast (d : T → ℚ) : ‖(fun i => (d i:ℂ))‖ ≤ ‖d‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (by rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]; exact norm_le_pi_norm ..)

lemma grid_zero (hr : 0 < r) (k : ℕ) (b : T → ℚ) (g : Grid U k) :
    (S.warp r).grid k b 0 g = (S.warp r).grid k 0 0 g := by
  ext; simp [Warp.grid, Warp.z, warp, hr.ne']

lemma grid_sub (hr : 0 < r) (k : ℕ) (b : T → ℚ) (σ : ℂ) (g : Grid U k) :
    ‖(S.warp r).grid k b σ g - (S.warp r).grid k b 0 g‖ ≤
      (k:ℝ)^r * (‖σ‖^r * ‖b‖) := by
  have he : (S.warp r).grid k b σ g - (S.warp r).grid k b 0 g =
      (σ * g.1.val)^r • fun i => (b i : ℂ) := by
    ext; simp [Warp.grid, Warp.z, warp, hr.ne']
  rw [he, norm_smul, norm_pow, norm_mul, Complex.norm_natCast, mul_pow,
    mul_comm (‖σ‖^r), mul_assoc]
  gcongr
  · exact g.1.isLt.le
  · exact vec_norm_cast b

lemma grid_bound (hr : 0 < r) (k : ℕ) (K : ℝ) :
    ∃ J : ℝ, ∀ b σ, ‖σ‖^r * ‖b‖ ≤ K →
      ∀ g, ‖(S.warp r).grid k b σ g‖ ≤ J := by
  obtain ⟨J,hJ⟩ := (Set.finite_range fun g => ‖(S.warp r).grid k 0 0 g‖).bddAbove
  refine ⟨(k:ℝ)^r*K + J, fun b σ h g => (norm_le_norm_sub_add _ ((S.warp r).grid k b 0 g)).trans
    (add_le_add ((S.grid_sub hr k b σ g).trans (by gcongr))
      (by rw [S.grid_zero hr k b]; exact hJ ⟨g,rfl⟩))⟩

omit [DecidableEq T] in
lemma thin {k : ℕ} {ι : Type} (W : ι → T → ℂ)
    (f : T → ℂ) (hne : f ≠ 0) (hw : ∀ i, f ⬝ᵥ W i = 0) :
    Thin 1 k W := by
  classical
  obtain ⟨i,-⟩ := Function.ne_iff.mp hne
  have hc : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨_, Nat.sub_le (Fintype.card T) 1,
    covered_of_hyperplanes f hne {0} ?_ (by simp [hw])⟩
  rw [Nat.cast_sub hc]
  simp

/-! ## Terminal geometry -/

open scoped Topology

lemma tends_growth {N : ℝ} (hN : 0 < N) :
    Tendsto (fun m : ℕ => Real.exp ((m:ℝ)/N)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hN)

variable {N : ℝ} {k : ℕ}

variable (c α D) in
public theorem terminal (hr : 0 < r) (hk : 0 < k) (w : ℕ) (hN : 0 < N) :
    ∀ᶠ m in atTop, ∀ (t : Tag C p m) (d : Offset c α D m) (A : ℂ) f,
      S.Band C α A t f → t.b = S.bias d.u d.v → t.Terminal (S.warp r) 8 k w N := by
  obtain ⟨K,hK,h⟩ := S.bias_tiny (c := c) (α := α) (D := D)
  obtain ⟨J,hJ⟩ := S.grid_bound hr w K
  filter_upwards [(tends_growth hN).eventually (eventually_ge_atTop J),
    (tends_growth (by norm_num : (0:ℝ) < 8)).eventually
      (eventually_ge_atTop (op C.P⁻¹.val * ((w:ℝ)^r * K)))] with m hm hdec t d A f hf he
  have hb : ‖t.b‖ ≤ K * Real.exp (-(m:ℝ)/4) := he ▸ h d
  constructor
  · intro g
    refine (hJ _ _ ?_ g).trans hm
    rw [norm_one, one_pow, one_mul]
    exact hb.trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))))
  · refine (thin _ _ (S.delta_ne C α) ?_).mono hk one_pos (by norm_num)
    rintro ⟨g,s⟩
    rw [Tag.nodes, he]
    exact (congrFun (S.change_node C (hf s) r d.u d.v 0 g) disRow).trans
      (by simp [disRow, hr.ne'])
  · rintro ⟨g,s⟩
    simp only [Tag.nodes, samplePt, add_sub_add_left_eq_sub, ← mulVec_sub]
    refine (matrix_bound _ (S.grid_sub hr w t.b 1 g)).trans ?_
    rw [norm_one, one_pow, one_mul,
      show -(m:ℝ)/8 = m/8 + -(m:ℝ)/4 by ring, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hdec (Real.exp_nonneg _))
    rw [mul_assoc, mul_assoc ((w:ℝ)^r)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _)

/-! ## Good geometry -/

lemma ampTriangle (hr : 0 < r) (hk : 0 < k) (α : ℂ) {A : ℂ} (hA : A ≠ 0) (B : ℝ) :
    ∃ h, ∀ m (t : Tag C p m) (f : C.Sheet t.A → ℚ) (u v : ℚ) (σ : ℂ)
      (s : Fin k → C.Sheet t.A) (a : ℚ),
      S.Band C α A t f → t.b = S.bias u v →
      -(σ^r * ((v:ℂ) - u * α)) = 1 →
      (∀ j, f (s j) = a + j.val/(k:ℚ)) →
      (∀ i, ‖t.nodes (S.warp r) k σ i‖ ≤ B) →
      Resolves (k-1) h (fun i : Fin k × Grid U k => t.nodes (S.warp r) k σ (i.2,s i.1)) := by
  have hx : Function.Injective (fun i : Fin k => (i.val : ℂ)^r) := by
    intro i j hij
    dsimp only at hij
    have : i.val ^ r = j.val ^ r := by exact_mod_cast hij
    exact Fin.ext (Nat.pow_left_injective hr.ne' this)
  have hz : Function.Injective (fun l : Fin k => (l.val : ℂ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hy : Function.Injective (fun j : Fin k => A * ((j.val:ℂ)/k)) :=
    fun _ _ h => hz ((div_left_inj' (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)).mp
      (mul_left_cancel₀ hA h))
  obtain ⟨h, hh⟩ := triangle hk hx hy hz (S.change C α) S.axes_card B
  refine ⟨h, fun m t f u v σ s a hf he hσ hs hb =>
    hh _ (fun i => A*a - (σ*i.val)^r * u)
      (fun j l => (S.period C *ᵥ (fun i => (t.d (s j) i:ℂ))) (freeRow l))
      (fun _ => hb _) ?_⟩
  intro j i g
  simp only [Tag.nodes, he, S.change_node C (hf (s j)), hσ, one_mul, hs]
  push_cast
  rw [mul_add, add_sub_right_comm]

variable (c α D) in
public theorem good (hr : 0 < r) {A : ℂ} (hA : A ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hk : 0 < k) (hN : 0 < N) :
    ∀ᶠ m in atTop, ∀ (t : Tag C p m) (d : Offset c α D m) f,
      t.Fair H → S.Band C α A t f → Strips k f →
      t.b = S.bias d.u d.v → t.Good (S.warp r) k N := by
  obtain ⟨K,hK⟩ := S.amplified (c := c) (α := α) (D := D) hr
  obtain ⟨J,hJ⟩ := S.grid_bound hr k K
  obtain ⟨h,hh⟩ := S.ampTriangle (p := p) C hr hk α hA (H + op C.P⁻¹.val * J)
  filter_upwards [(tends_growth hN).eventually (eventually_ge_atTop J),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop h)] with m hm hm'
  rintro t d f ht hf ⟨I,e,he⟩ hb
  obtain ⟨σ,hσ,hσ',hσ''⟩ := hK d
  have grid := hJ t.b σ (hb.symm ▸ hσ')
  refine ⟨σ,hσ, fun g => (grid g).trans hm, I, ?_,
    (Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodComm ..)), fun i => ?_⟩
  · have : Fintype.card (C.Sheet t.A) = t.A.deg :=
      t.A.card_fiber ((C.line.mem_poles ..).not.mp C.anchor.property)
    rw [← this, ← Fintype.card_congr e]
    simp
  · obtain ⟨a, ha⟩ := he i
    refine (hh m t f d.u d.v σ (fun j => e (i,j)) a hf hb hσ'' ha ?_).mono hm'
    rintro ⟨g,s⟩
    rw [Tag.nodes, samplePt]
    exact (norm_add_le ..).trans (add_le_add
      ((vec_norm_cast _).trans ((pi_norm_le_iff_of_nonneg hH).mpr fun i =>
        (ht.lifts s i).bound))
      (matrix_bound _ (grid g)))

end Screen
end OAI.NumberTheory.Transcendence.MumfordTate.B
