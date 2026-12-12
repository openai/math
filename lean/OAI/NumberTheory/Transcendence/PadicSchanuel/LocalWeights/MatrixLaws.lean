module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Basic
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
# Matrix contraction laws for local weights

Local maps act by contraction. General matrix kernels can be bounded
either by a finite tensor supply and an operator estimate, or by the
thermal price of the kernel itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat UltrametricAbsoluteValue
open Filter Topology
open scoped Classical Matrix

variable {F : Type} [Field F] {X Y : Type}

lemma TensorSupplyBound.of_pure [Finite X] {L : Layout Plane X} {x : X → F}
    (h : L.Pure x) : TensorSupplyBound L x 0 := by
  -- As Tensor/Price/Basic: Layout.Pure.supply
  let W := Wires.empty Plane
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by simp [W,Wires.empty,Wires.cost]
  have he : W.tensor F a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  refine ⟨insert 0 L.finite_supp.toFinset, Finset.insert_nonempty ..,
    fun i hi => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hi),
    0, Unit, inferInstance, fun _ => x, fun _ => W, by simp [bits],
    by simp, fun _ => ⟨hc.le, ?_⟩⟩
  simpa only [he,one_mul] using
    Layout.res_pull_mul (W.tensor F) (L.local_const W.layout a) h

variable [UltrametricAbsoluteValue F]

lemma EntrywiseNormBound.policy [DecidableEq Y] (f : X → Y) :
    EntrywiseNormBound (policy F f) 1 :=
  ⟨zero_le_one, fun i j => by
    simp only [Schanuel.ThermalPrice.policy, Matrix.of_apply]
    split <;> simp⟩

namespace NonarchimedeanPrice
variable {t : ℝ} (P : NonarchimedeanPrice F t) [Nonempty X] [Nonempty Y]

lemma pure_kernel [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F} {b : ℝ}
    (h : (LX.prod LY).Pure (vec M)) (hop : EntrywiseNormBound M b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y := by
  have bnd := P.batch (TensorSupplyBound.of_pure h) y
  rw [Real.rpow_zero, one_mul] at bnd
  exact bnd.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (matrixMaxNorm_nonneg _) hop.le P.tpos.le) (P.nonneg ..))

lemma pure_mono [Fintype X] [Fintype Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F}
    (h : (LX.prod LY).Pure (vec M)) (hop : EntrywiseNormBound M 1) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by
  simpa using P.pure_kernel h hop y

section
variable [Finite X] [Finite Y] {LX : Layout Plane X} {LY : Layout Plane Y}

lemma pull_le {f : X → Y} (hl : LX.Local LY f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  rw [← policy_apply]
  exact P.pure_mono (policy_pure hl) (EntrywiseNormBound.policy f) y

lemma pull_eq {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y : Y → F)
    (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  apply le_antisymm (P.pull_le hl y)
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_mono (policy_transpose_pure hl) (EntrywiseNormBound.policy f).transpose _

lemma equiv {e : X ≃ Y} (hl : LX.Local LY e) (y) :
    P.ρ LX (y ∘ e) = P.ρ LY y :=
  P.pull_eq hl e.injective y (fun j h => (h (e.surjective j)).elim)

lemma comap (L : Layout Plane Y) (e : X ≃ Y) (y) :
    P.ρ (L.comap e) (y ∘ e) = P.ρ L y :=
  P.equiv (L.local_comap e) y

@[simp] lemma pow (L : Layout Plane X) (x) (n : ℕ) :
    P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  simp [Layout.pow, tpow, P.prod]

-- As Profile.mul
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    P.ρ (L.prod M) (tmul T U) = P.ρ L T * P.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let a (i : Bool) : A i → F := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun b => (b true, b false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have he : (Layout.pi l).Local (L.prod M) e := fun _ _ _ h => ⟨h true, h false⟩
  have ta : tpi a = tmul T U ∘ e := by ext; rw [tpi_apply, Fintype.prod_bool]; rfl
  rw [← P.equiv he, ← ta, P.prod, Fintype.prod_bool]

end

lemma unit (L : Layout Plane Unit) : P.ρ L 1 = 1 := by
  let e : (Fin 0 → Unit) ≃ Unit :=
    ⟨fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim .., fun _ => rfl⟩
  have he : (L.pow 0).Local L e := fun s _ _ _ => L.refl s ()
  rw [← P.equiv he, show (1 : Unit → F) ∘ e = tpow 1 0 by ext; simp [tpow], P.pow, pow_zero]

lemma smul_le [Finite X] (L : Layout Plane X) (x) (c : F) :
    P.ρ L (c • x) ≤ ν c ^ t * P.ρ L x := by
  cases nonempty_fintype X
  have h : (L.prod L).Pure (vec (c • policy F (id : X → X))) :=
    ((L.prod L).pure_const c).mul (policy_pure L.local_id)
  simpa [Matrix.smul_mulVec, policy_apply] using
    P.pure_kernel h ((EntrywiseNormBound.policy _).smul c) x

lemma zero [Finite X] (L : Layout Plane X) : P.ρ L 0 = 0 := by
  exact le_antisymm (by simpa [Real.zero_rpow P.tpos.ne'] using P.smul_le L 0 0)
    (P.nonneg ..)

lemma smul [Finite X] (L : Layout Plane X) (x) (c : F) :
    P.ρ L (c • x) = ν c ^ t * P.ρ L x := by
  by_cases hc : c = 0
  · simp [hc, P.zero, Real.zero_rpow P.tpos.ne']
  apply le_antisymm (P.smul_le ..)
  have h := P.smul_le L (c • x) c⁻¹
  rw [inv_smul_smul₀ hc, map_inv₀, Real.inv_rpow (ν.nonneg _)] at h
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (ν.pos hc) _)).mp h

lemma const (L : Layout Plane Unit) (c : F) : P.ρ L (fun _ => c) = (ν c) ^ t := by
  rw [show (fun _ => c) = c • (1 : Unit → F) by ext; simp, P.smul, P.unit, mul_one]

lemma lower [Finite X] (L : Layout Plane X) (x) (i : X) : (ν (x i)) ^ t ≤ P.ρ L x := by
  rw [← P.const (Layout.atom 0 _)]
  exact P.pull_le ((Layout.atom 0 Unit).local_const L i) x

lemma eu_le [Fintype X] (L : Layout Plane X) (x) : vectorSupNorm x ^ t ≤ P.ρ L x := by
  obtain ⟨i, hi⟩ := exists_norm_eq_vectorSupNorm x
  rw [hi]; exact P.lower L x i

lemma pos [Finite X] (L : Layout Plane X) {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  cases nonempty_fintype X
  exact (Real.rpow_pos_of_pos (vectorSupNorm_pos hx) _).trans_le (P.eu_le ..)

lemma pure [Fintype X] {L : Layout Plane X} {x} (hx : L.Pure x) :
    P.ρ L x = vectorSupNorm x ^ t := by
  refine le_antisymm ?_ (P.eu_le ..)
  let M : Matrix X Unit F := Matrix.of fun i _ => x i
  let R := Layout.atom (0 : Plane) Unit
  have k : (L.prod R).Pure (vec M) := hx.pull (L.local_fst R)
  simpa only [show M *ᵥ 1 = x by ext; simp [Matrix.mulVec, dotProduct, M], P.unit, mul_one]
    using P.pure_kernel k (EntrywiseNormBound.col _) 1

lemma single [Finite X] [DecidableEq X] (L : Layout Plane X) (i : X) (c : F) :
    P.ρ L (Pi.single i c) = (ν c) ^ t := by
  rw [← P.pull_eq ((Layout.atom 0 Unit).local_const L i) (fun _ _ _ => rfl)]
  · simpa [Function.comp_def] using P.const (Layout.atom 0 Unit) c
  · simp +contextual

section
variable [Finite X] (L : Layout Plane X)

lemma neg (x) : P.ρ L (-x) = P.ρ L x := by simpa using P.smul L x (-1)

lemma add {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u)
    (x y) :
    P.ρ L (x+y) ^ u⁻¹ ≤
      P.ρ L x ^ u⁻¹ + P.ρ L y ^ u⁻¹ := by
  simpa [Fintype.sum_bool] using P.sum hs hL hu hu' (fun b => cond b x y)

lemma dist_le {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u)
    (x y) :
    dist (P.ρ L x ^ u⁻¹) (P.ρ L y ^ u⁻¹) ≤
      P.ρ L (x-y) ^ u⁻¹ := by
  have a := P.add L hs hL hu hu' (x-y) y
  have b := P.add L hs hL hu hu' (-(x-y)) x
  rw [P.neg, neg_sub] at b
  rw [sub_add_cancel] at a b
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma log_pow (x) (n : ℕ) : P.log (L.pow n) (tpow x n) = n * P.log L x := by
  simp [log, Real.log_pow]

lemma log_mul [Finite Y] (LY : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod LY) (tmul x y) = P.log L x + P.log LY y := by
  unfold log; rw [P.mul, Real.log_mul (P.pos L hx).ne' (P.pos LY hy).ne']

lemma log_smul {c : F} {x} (hc : c ≠ 0) (hx : x ≠ 0) :
    P.log L (c • x) = t * Real.log (ν c) + P.log L x := by
  have hc' := ν.pos hc
  unfold log
  rw [P.smul, Real.log_mul (Real.rpow_pos_of_pos hc' t).ne' (P.pos L hx).ne', Real.log_rpow hc']

end

lemma log_prod {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [P.prod, Real.log_prod (by exact fun i _ => (P.pos _ (hx i)).ne')]

variable [Fintype X] [Fintype Y]

lemma contract (LX : Layout Plane X) (LY : Layout Plane Y)
    (M : Matrix X Y F) (y) :
    P.ρ LX (M *ᵥ y) ≤ P.ρ (LX.prod LY) (vec M) * P.ρ LY y := by
  rw [← P.mul]
  let Z := (X × Y) × Y
  let LZ := (LX.prod LY).prod LY
  let f : X × Z → X × Y := fun (x, (_, y')) => (x, y')
  let g : X × Z → X × Y := fun (_, (t, _)) => t
  have hf : (LX.prod LZ).Local (LX.prod LY) f :=
    fun _ _ _ h => ⟨h.1,h.2.2⟩
  have hg : (LX.prod LZ).Local (LX.prod LY) g :=
    fun _ _ _ h => h.2.1
  let N : Matrix X Z F := Matrix.of fun x z => if f (x,z) = g (x,z) then 1 else 0
  have h : (LX.prod LZ).Pure (vec N) := Layout.pure_eq hf hg
  have op : EntrywiseNormBound N 1 := by
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [N, Matrix.of_apply]
    split <;> simp
  have act : N *ᵥ tmul (vec M) y = M *ᵥ y := by
    ext x
    change ∑ i : (X × Y) × Y, _ = _
    rw [Fintype.sum_prod_type_right]
    simp [N, Matrix.mulVec, dotProduct, f, g, vec]
  rw [← act]
  exact P.pure_mono h op _

end NonarchimedeanPrice

lemma LocalProfileBound.kernel {t} {P : NonarchimedeanPrice F t} {v : Profile}
    {σ : ℂ → F} {K : Subfield ℂ} (hf : LocalProfileBound P v σ K)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : EntrywiseNormBound (M.map σ) b) (y : Y → F) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y :=
  (P.contract ..).trans <| mul_le_mul_of_nonneg_right
    ((hf.upper _ (x := vec M) (fun _ => h _ _)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vectorSupNorm_nonneg _) hop.le P.tpos.le)
        (v.nonneg ..)) (P.nonneg ..)

lemma LocalProfileBound.congr {t} {P : NonarchimedeanPrice F t} {v : Profile}
    {σ σ' : ℂ → F} {K : Subfield ℂ} (hf : LocalProfileBound P v σ K)
    (h : ∀ x ∈ K, σ x = σ' x) : LocalProfileBound P v σ' K where
  upper L x hx := by
    rw [← show σ ∘ x = σ' ∘ x from funext fun i => h _ (hx i)]
    exact hf.upper L hx

namespace NonarchimedeanPrice
variable {t : ℝ} (P : NonarchimedeanPrice F t) {I : Type}
variable [Nonempty X] [Fintype I]
variable {L : Layout Plane X} {s : Finset Plane}

section
variable [Finite X]

lemma sum_le [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → F} {b} (h : ∀ i, P.ρ L (x i) ≤ b) :
    P.ρ L (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ width s * b := by
  have hc : Continuous (fun u : ℝ => (Fintype.card I : ℝ) ^ u * b) := by
    fun_prop (disch := positivity)
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (width s))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hw : 0 < u := (PeriodRelations.TensorCost.width_nonneg s).trans_lt hu
  have hb := (P.nonneg ..).trans (h (Classical.arbitrary I))
  rw [← Real.rpow_le_rpow_iff (P.nonneg ..) (by positivity) (inv_pos.mpr hw),
      Real.mul_rpow (by positivity) hb, Real.rpow_rpow_inv (by positivity) hw.ne']
  refine (P.sum hs hL hw (le_of_lt hu) x).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.rpow_le_rpow (P.nonneg ..) (h i) (inv_pos.mpr hw).le)

lemma log_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {x : I → X → F} (hx : ∑ i, x i ≠ 0) {b} (h : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ width s * Real.log (Fintype.card I) + b := by
  rcases isEmpty_or_nonempty I with e|hne
  · simp at hx
  rw [← Real.exp_le_exp, P.exp_log L hx, Real.exp_add, mul_comm (width s),
      ← Real.rpow_def_of_pos (by positivity)]
  apply P.sum_le hs hL
  intro i
  by_cases hi : x i = 0
  · rw [hi, P.zero]; positivity
  · rw [← P.exp_log L hi, Real.exp_le_exp]
    exact h i hi

lemma mask_bound {m : X → F} {b} (hm : L.Pure m) (hb : ∀ i, ν (m i) ≤ b) (x) :
    P.ρ L (fun i => m i * x i) ≤ b ^ t * P.ρ L x := by
  cases nonempty_fintype X
  rw [show (fun i => m i * x i) = Matrix.diagonal m *ᵥ x by ext; simp [Matrix.mulVec_diagonal]]
  refine P.pure_kernel ?_ (EntrywiseNormBound.diagonal m ((ν.nonneg _).trans (hb (Classical.arbitrary X))) hb) x
  refine ((hm.pull (L.local_fst L)).mul
    (Layout.pure_eq (K := F) (L.local_fst L) (L.local_snd L))).congr ?_
  simp [vec, Matrix.diagonal_apply]

lemma mask {m : X → F} (hm : L.Pure m) (hb : ∀ i, ν (m i) ≤ 1) (x) :
    P.ρ L (fun i => m i * x i) ≤ P.ρ L x := by
  simpa using P.mask_bound hm hb x

end

lemma crude [Fintype X] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x) :
    P.ρ L x ≤ (Fintype.card X : ℝ) ^ width s * vectorSupNorm x ^ t := by
  conv_lhs => rw [show x = ∑ i, Pi.single i (x i) from by ext; simp [Pi.single_apply]]
  refine P.sum_le hs hL fun i => ?_
  rw [P.single]
  exact Real.rpow_le_rpow (ν.nonneg _) (norm_le_vectorSupNorm ..) P.tpos.le

end NonarchimedeanPrice

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
