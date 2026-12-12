module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Shape
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.SurfaceGrowth
import OAI.NumberTheory.Transcendence.MatrixApprox.RankErr
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Cauchy

/-!
# Finite approximation of relative variation

`Seam` from `Thin`; `Clarity` from `Seam`.

 In particular, relies on earlier
rank and error algebra, Taylor bounds, recipe growth,
Puiseux. Also uses PuiseuxBounds motion laws, as in the evaluation
work upstream.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems CompositeHeights PuiseuxBounds FourierGates VolumeComparison Puiseux
open Filter Real _root_.Topology
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Applying thinness -/
private lemma fuse_pi (z : Bool → ℂ) : fuse (z true) (z false) = z := by
  funext b; cases b <;> rfl

private lemma branch
    {A I : Type} [CommRing A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {H H₀ : ℝ}
    {u : Bool → ℂ} (bu : a.Bloom m V L σ (u true) (u false) H H₀)
    {j : a.J} {x} (hx : inside V (a.i j) x) (p : a.Tip m j x)
    {γ : ℂ → Bool → ℂ} (γ₀ : γ 0 = u) (γA : AnalyticAt ℂ γ 0)
    (b : ∀ᶠ z in 𝓝 (0 : ℂ), a.Bloom m V L σ (γ z true) (γ z false) H H₀) :
    ∃ P : ℂ → (a.W j).F →+* ℂ, P 0 = (bu.safe j p hx).hear ∧
      (∀ f, AnalyticAt ℂ (fun z => P z f) 0) ∧
      ∀ z (h : p.Safe σ (γ z true) (γ z false)), P z = h.hear := by
  classical
  subst u
  let P := fun z => if h : p.Safe σ (γ z true) (γ z false)
    then h.hear else (bu.safe j p hx).hear
  refine ⟨P, dite_eq_left (bu.safe j p hx), fun f => ?_, fun _ h => dite_eq_left h⟩
  have ha : AnalyticAt ℂ (fun z => eval σ (γ z) (p.π f)) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at γA ⊢
    filter_upwards [b, γA] with z bz hz
    have h := bz.diff j p hx f
    rw [fuse_pi] at h
    exact h.comp _ hz
  refine ha.congr ?_
  filter_upwards [b] with z bz
  simp [P, bz.safe j p hx, Reed.Safe.hear_apply, fuse_pi]

public theorem Seam.of_prerequisites (thin : Thin) (law : PuiseuxBounds.Principle) : Seam := by
  intro A I _ _ _ B m V a σ ready
  choose c hc using fun j => thin (B (a.i j)).C (a.W j).F (a.W j).kit
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, ?_⟩
  intro L H H₀ u b j x y hx hy p q X _ _ ρ d l t f
  have bu := b.self_of_nhds
  obtain ⟨W, hW, help⟩ := hc j a.b (ready j) σ ρ d l t (bu.safe j p hx).hear
    (bu.safe j q hy).hear
  have cj := Nat.mul_le_mul_right (Fintype.card X)
    (Nat.mul_le_mul_right (1+t) (hC (Set.mem_range_self j)))
  refine ⟨W, hW.trans cj, ?_⟩
  intro γ γ₀ γA T
  have bg := (γ₀ ▸ γA.continuousAt : Tendsto γ (𝓝 0) (𝓝 u)).eventually b
  obtain ⟨P, P₀, Pa, Ph⟩ := branch bu hx p γ₀ γA bg
  obtain ⟨Q, Q₀, Qa, Qh⟩ := branch bu hy q γ₀ γA bg
  obtain ⟨Ta, mbr, rank⟩ := help P Q Pa Qa P₀ Q₀ (by
    filter_upwards [bg] with z bz
    rw [Ph z (bz.safe j p hx), Qh z (bz.safe j q hy)]
    refine ⟨fun a ha => ?_, fun a => ?_⟩
    · rw [Reed.Safe.hear_apply, Reed.linesUp (law.motion m) p (.inr rfl) a ha, eval_C]
    · simp only [Reed.Safe.hear_apply, origin, RingHom.comp_apply, Reed.base])
  have eq : T =ᶠ[𝓝 0] fun z =>
      step (B (a.i j)).C (a.W j).F (a.W j).kit σ ρ (P z) (Q z) true d l := by
    filter_upwards [bg] with z bz
    have hp := bz.safe j p hx
    have hq := bz.safe j q hy
    rw [Ph z hp, Qh z hq]
    simpa only [fuse_pi, f, T] using (eval_step hp hq (a.W j).kit ρ true d l).2
  simp only [tcoeff_congr eq]
  exact ⟨Ta.congr eq.symm, mbr, fun z => (rank z).trans cj⟩

namespace Clear
open MatrixApprox

/-! ### Error algebra

Cf. `Near`, here in complex operator norm
and relative rank, products estimated dimension-free. -/

private lemma exp_add_one (x : ℝ) : exp x + exp x ≤ exp (x + 1) := by
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

private def Loss {X : Type} [Fintype X] [DecidableEq X]
    (r e : ℝ) (M : Matrix X X ℂ) : Prop :=
  ∃ E, RankErr r M E ∧ ‖E‖ ≤ exp e

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {r s e f : ℝ} {M N : Matrix X X ℂ}

private lemma Loss.zero (hr : 0 ≤ r) : Loss r e (0 : Matrix X X ℂ) :=
  ⟨0, (RankErr.refl _).mono hr, (norm_zero.trans_le (exp_pos _).le)⟩

private lemma Loss.mono (h : Loss r e M) (hrs : r ≤ s) (hef : e ≤ f) :
    Loss s f M := by
  obtain ⟨_, m, small⟩ := h
  exact ⟨_, m.mono hrs, small.trans (exp_le_exp.mpr hef)⟩

private lemma Loss.neg (h : Loss r e M) : Loss r e (-M) := by
  obtain ⟨E, m, small⟩ := h
  exact ⟨-E, by simpa using m.smul (-1), by simpa using small⟩

private lemma Loss.add (h : Loss r e M) (h' : Loss s e N) :
    Loss (r + s) (e + 1) (M + N) := by
  obtain ⟨E, m, em⟩ := h
  obtain ⟨F, n, fn⟩ := h'
  refine ⟨E + F, ?_, (norm_add_le ..).trans ((add_le_add em fn).trans (exp_add_one _))⟩
  rw [RankErr, add_mul, add_sub_add_comm]
  exact m.low.add n.low

private lemma Loss.mul_left (h : Loss r e M) (h' : ‖N‖ ≤ exp f) :
    Loss r (e + f) (N * M) := by
  obtain ⟨_, m, small⟩ := h
  refine ⟨_, m.mul_left N, (norm_mul_le ..).trans ?_⟩
  rw [add_comm, exp_add]
  exact mul_le_mul h' small (norm_nonneg _) (exp_pos _).le

private lemma Loss.mul_right (h : Loss r e M) (h' : ‖N‖ ≤ exp f) :
    Loss r (e + f) (M * N) := by
  obtain ⟨_, m, small⟩ := h
  refine ⟨_, m.mul_right N, (norm_mul_le ..).trans ?_⟩
  rw [exp_add]
  exact mul_le_mul small h' (norm_nonneg _) (exp_pos _).le

private lemma Loss.kron_left {N : Matrix Y Y ℂ} (h : Loss r e M) (h' : ‖N‖ ≤ exp f) :
    Loss r (e + f) (N ⊗ₖ M) := by
  obtain ⟨_, m, small⟩ := h
  refine ⟨_, m.kronecker_left N, ?_⟩
  rw [add_comm, exp_add, ← opNorm_none, opNorm_kron, opNorm_none, opNorm_none]
  exact mul_le_mul h' small (norm_nonneg _) (exp_pos _).le

private lemma Loss.kron_right {N : Matrix Y Y ℂ} (h : Loss r e M) (h' : ‖N‖ ≤ exp f) :
    Loss r (e + f) (M ⊗ₖ N) := by
  obtain ⟨_, m, small⟩ := h
  refine ⟨_, m.kronecker_right N, ?_⟩
  rw [exp_add, ← opNorm_none, opNorm_kron, opNorm_none, opNorm_none]
  exact mul_le_mul small h' (norm_nonneg _) (exp_pos _).le

private lemma Loss.reindex (h : Loss r e M) (p : X ≃ Y) :
    Loss r e (M.reindex p p) := by
  obtain ⟨_, m, small⟩ := h
  refine ⟨_, m.reindex p p, ?_⟩
  rwa [← opNorm_none, opNorm_reindex, opNorm_none]

end

/-! ### Through a knot -/

private def Holds (P : Leaves (Puiseux Bool qbar)) (n : ℕ) (σ : qbar →+* ℂ)
    (u : Bool → ℂ) (b : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (Puiseux Bool qbar)},
    Knot P n M → AbsoluteM σ u M ∧ ‖evalM σ u M‖ ≤ exp b

private lemma knot_loss {P : Leaves (Puiseux Bool qbar)} {n l : ℕ}
    {σ : qbar →+* ℂ} {b r e : ℝ} {u v : Bool → ℂ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hu : Holds P n σ u b) (hv : Holds P n σ v b)
    (thin : ∀ {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (Puiseux Bool qbar)},
      P M → Loss r e (evalM σ v M - evalM σ u M))
    {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (Puiseux Bool qbar)}
    (h : Knot P l M) (le : l ≤ n) :
    Loss (2^l * r) (e + l * (b + 1)) (evalM σ v M - evalM σ u M) := by
  have r0 (l : ℕ) : 0 ≤ 2^l * r := by positivity
  have rs (l : ℕ) : 2^(l+1) * r = 2^l * r + 2^l * r := by ring
  have es (l : ℕ) : e + (↑(l+1) : ℝ) * (b + 1) = e + l * (b + 1) + b + 1 := by
    push_cast; ring
  have same {l : ℕ} {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (Puiseux Bool qbar)}
      (eq : evalM σ v M = evalM σ u M) :
      Loss (2^l * r) (e + l * (b + 1)) (evalM σ v M - evalM σ u M) := by
    rw [eq, sub_self]
    exact .zero (r0 l)
  induction h with
  | seed h =>
    exact (thin h).mono
      (le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num)))
      (le_add_of_nonneg_right (by positivity))
  | perm =>
    apply same
    ext
    simp [Equiv.pmat, apply_ite]
  | single =>
    apply same
    ext
    simp [Matrix.single, apply_ite]
  | zero => exact same (by ext; simp)
  | @neg l _ _ _ A _ ih =>
    have eq z : evalM σ z (-A) = - evalM σ z A := by ext; simp
    rw [eq, eq, ← neg_sub', rs, es]
    exact (ih (Nat.le_of_succ_le le)).neg.mono (le_add_of_nonneg_right (r0 l)) (by linarith)
  | reindex p _ ih =>
    rw [rs, es]
    exact ((ih (Nat.le_of_succ_le le)).reindex p).mono (le_add_of_nonneg_right (r0 _))
      (by linarith)
  | add a c i j =>
    have le' := Nat.le_of_succ_le le
    have au := hu (a.mono le')
    have av := hv (a.mono le')
    have cu := hu (c.mono le')
    have cv := hv (c.mono le')
    rw [rs, es, evalM_add au.1 cu.1, evalM_add av.1 cv.1, add_sub_add_comm]
    exact ((i le').add (j le')).mono le_rfl (by linarith)
  | mul a c i j =>
    have le' := Nat.le_of_succ_le le
    have au := hu (a.mono le')
    have av := hv (a.mono le')
    have cu := hu (c.mono le')
    have cv := hv (c.mono le')
    rw [rs, es, evalM_mul au.1 cu.1, evalM_mul av.1 cv.1]
    convert ((i le').mul_right cv.2).add ((j le').mul_left au.2) using 1
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  | kron a c i j =>
    have le' := Nat.le_of_succ_le le
    have au := hu (a.mono le')
    have av := hv (a.mono le')
    have cu := hu (c.mono le')
    have cv := hv (c.mono le')
    rw [rs, es, evalM_kron au.1 cu.1, evalM_kron av.1 cv.1]
    convert ((i le').kron_right cv.2).add ((j le').kron_left au.2) using 1
    ext; simp; ring

private lemma splice_clarified {P : Leaves (Puiseux Bool qbar)} {n : ℕ}
    {σ : qbar →+* ℂ} {e : Bool → ℕ+} {S : Bool → ℝ} {H ρ N δ D : ℝ}
    (hH : 0 ≤ H) (hρ : 0 < ρ) (hN : 0 < N) (hd : 1 ≤ D)
    (holds : ∀ θ, Holds P n σ (tint e S θ) (H*D))
    (thin : ∀ θ φ, dist θ φ ≤ δ →
      ∀ {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (Puiseux Bool qbar)},
      P M → Loss (ρ / 2^n) (-(N + H + n * (H + 1)) * D)
        (evalM σ (tint e S φ) M - evalM σ (tint e S θ) M))
    {X : Type} [Fintype X] [DecidableEq X] {g : (Matrix X X (Puiseux Bool qbar))ˣ}
    (h : Splice P n g) :
    Clarified e σ S (2*H + 2) ρ N δ D g := by
  have hD : 0 ≤ D := zero_le_one.trans hd
  have hHD : 0 ≤ H * D := mul_nonneg hH hD
  have f θ := holds θ h.1
  have i θ := holds θ h.2
  have cancel θ : evalM σ (tint e S θ) (g⁻¹).val * evalM σ (tint e S θ) g.val = 1 := by
    rw [← evalM_mul (i θ).1 (f θ).1, Units.inv_mul, evalM_one]
  have more : exp (H * D) ≤ exp ((2*H + 2) * D) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hD)
  refine ⟨fun θ => ⟨(f θ).1, (f θ).2.trans more⟩,
    fun θ => ⟨(i θ).1, (i θ).2.trans more⟩, cancel, ?_⟩
  intro θ φ near
  rw [← cancel θ, ← mul_sub]
  have loss := (knot_loss hHD (by positivity)
    (holds θ) (holds φ) (thin θ φ near) h.1 le_rfl).mul_left (i θ).2
  rw [mul_div_cancel₀ _ (by positivity)] at loss
  obtain ⟨E, rank, small⟩ := loss.mono (f := -N * D) le_rfl (by
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)])
  refine ⟨_, E, (sub_add_cancel _ _).symm, rank, ?_, small⟩
  have fe := ((norm_sub_le ..).trans (add_le_add (f φ).2 (f θ).2)).trans (exp_add_one _)
  have m := mul_le_mul (i θ).2 fe (norm_nonneg _) (exp_pos _).le
  rw [← exp_add] at m
  have ee : ‖E‖ ≤ exp (H*D + (H*D + 1)) :=
    small.trans (exp_le_exp.mpr (by linarith [mul_nonneg hN.le hD]))
  refine (((norm_sub_le ..).trans (add_le_add ((norm_mul_le ..).trans m) ee)).trans
    (exp_add_one _)).trans (exp_le_exp.mpr ?_)
  linarith

/-! ### Taylor approximation -/

private lemma line_loss {X : Type} [Fintype X] [DecidableEq X]
    (F : (Bool → ℂ) → Matrix X X ℂ) {b J r σ : ℝ}
    (hJ : 1 ≤ J) {u v : Bool → ℂ} (near : dist u v ≤ r * exp (-J))
    (disk : ∀ (γ : ℂ → Bool → ℂ) (z : ℂ), AnalyticAt ℂ γ z → dist (γ z) u ≤ r →
      AnalyticAt ℂ (F ∘ γ) z ∧ ‖F (γ z)‖ ≤ exp b)
    (t : ℕ) (thin : ∀ γ : ℂ → Bool → ℂ, γ 0 = u → AnalyticAt ℂ γ 0 →
      ∀ z : ℂ, (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff (F ∘ γ) 0 i).rank ≤
        σ * (Fintype.card X : ℝ)) :
    Loss σ (b + 1 - J * (t+1 : ℝ)) (F v - F u) := by
  let z : ℂ := exp (-J)
  let γ (w : ℂ) := u + w • exp J • (v - u)
  have γ₀ : γ 0 = u := by simp [γ]
  have γz : γ z = v := by
    dsimp only [γ, z]
    rw [Complex.coe_smul, smul_smul, ← exp_add]
    simp
  have a w : AnalyticAt ℂ γ w := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have d : OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Disk 0 0 b (F ∘ γ) := by
    intro w hw
    simp only [dist_zero_right, neg_zero, exp_zero] at hw
    apply disk _ _ (a w)
    dsimp only [γ]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
    rwa [norm_smul, norm_of_nonneg (exp_pos _).le,
      ← dist_eq_norm, dist_comm, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg]
  have dz : dist z 0 ≤ exp (-J) := by simp [z, Complex.norm_exp]
  have tail := d.tail (by simpa using hJ) dz (t+1)
  rw [show Finset.range (t+1) = insert 0 (Finset.Icc 1 t) by ext; simp; omega,
    Finset.sum_insert (by simp), sub_zero, pow_zero, one_smul,
    show tcoeff (F ∘ γ) 0 0 = F u by simp [tcoeff, γ₀],
    Function.comp_apply, γz, norm_sub_rev, ← sub_sub, zero_sub, neg_mul,
    Nat.cast_add, Nat.cast_one] at tail
  refine ⟨_, ?_, tail⟩
  rw [RankErr, sub_sub_cancel]
  exact thin γ γ₀ (a 0) z

/-! ### Uniform constants on compact depth sets -/

private lemma tint_cont (e : Bool → ℕ+) :
    Continuous (Function.uncurry (tint e)) := by
  unfold Function.uncurry tint rad
  fun_prop

variable {A I : Type} [CommRing A] [Algebra ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {s : Set (Bool → ℝ)}

private lemma controlled (compact : IsCompact s) (surf : ∀ S ∈ s, Surface m V a L σ S)
    (n : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ H ≥ 0, ∃ r > 0, ∀ S ∈ s, ∀ θ u, dist u (tint (mesh a.e) S θ) ≤ r →
      (∃ b b₀, ∀ᶠ z in 𝓝 u, a.Bloom m V L σ (z true) (z false) b b₀) ∧
      ∀ D : ℝ, 1 ≤ D →
        Holds (Nodes m V a true (α*D) ⌈β*D⌉₊) n σ u (H*D) := by
  let T := (Function.uncurry (tint (mesh a.e))) '' (s ×ˢ Set.univ)
  have tc : IsCompact T := (compact.prod isCompact_univ).image (tint_cont _)
  have c : ∀ᶠ p : ℝ × (Bool → ℂ) in atTop ×ˢ 𝓝ˢ T,
      (∃ b b₀, ∀ᶠ z in 𝓝 p.2, a.Bloom m V L σ (z true) (z false) b b₀) ∧
      ∀ D : ℝ, 1 ≤ D →
        Holds (Nodes m V a true (α*D) ⌈β*D⌉₊) n σ p.2 (p.1*D) := by
    apply tc.mem_prod_nhdsSet_of_forall
    rintro _ ⟨⟨S, θ⟩, ⟨hs, -⟩, rfl⟩
    obtain ⟨M, hM, ov⟩ := (surf S hs).overtones n
    obtain ⟨b, b₀, bloom⟩ := (surf S hs).bloom
    rw [← Filter.eventually_mem_set]
    filter_upwards [
      tendsto_fst.eventually (eventually_ge_atTop (M*(β+2))),
      tendsto_snd.eventually (ov θ),
      tendsto_snd.eventually (bloom θ).eventually_nhds] with p mp g bl
    refine ⟨⟨b, b₀, bl⟩, ?_⟩
    intro D hd X _ _ Q k
    have d := zero_le_one.trans hd
    obtain ⟨ab, -, bound⟩ := g (knot_imp k Nodes.steps)
    rw [opNorm_none] at bound
    refine ⟨ab, le_exp_of_log_le (((le_max_right 0 _).trans bound).trans ?_)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mp d)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one (mul_nonneg hβ.le d)]) hM
  obtain ⟨H, hH, cH⟩ := ((eventually_ge_atTop 0).and c.curry).exists
  obtain ⟨r, hr, tube⟩ := (tc.nhdsSet_basis_uniformity
    Metric.uniformity_basis_dist_le).mem_iff.mp cH
  refine ⟨H, hH, r, hr, fun S hs θ u hu => ?_⟩
  have mem : tint (mesh a.e) S θ ∈ T := ⟨(S, θ), ⟨hs, trivial⟩, rfl⟩
  rw [dist_comm] at hu
  exact tube (Set.mem_iUnion₂_of_mem mem hu)

/-- Choose a fraction for Taylor truncation and a displacement cost J.
Eventually through width growth get the degree t that works. -/
private lemma fraction {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    (C : ℕ) (H K : ℝ) :
    ∃ J ≥ 1, ∀ᶠ (D : ℝ) in atTop,
      ∃ t : ℕ, (C : ℝ) * (1 + t) ≤ s * (α * D) ∧
        H * D + 1 - J * (t + 1) ≤ -K * D := by
  let g := s * α / (2 * (C + 1))
  have hg : 0 < g := by unfold g; positivity
  let J := max 1 ((K + H + 1) / g)
  have jp : 1 ≤ J := le_max_left ..
  have jp₀ : 0 ≤ J := zero_le_one.trans jp
  have jg : K + H + 1 ≤ J * g := (div_le_iff₀ hg).mp (le_max_right ..)
  refine ⟨J, jp, ?_⟩
  filter_upwards [eventually_ge_atTop (1 / g), eventually_ge_atTop 1] with D gd hd
  have d := zero_le_one.trans hd
  have t₁ := Nat.floor_le (mul_nonneg hg.le d)
  have t₂ := (Nat.lt_floor_add_one (g*D)).le
  refine ⟨⌊g*D⌋₊, ?_, ?_⟩
  · calc
      _ ≤ ((C:ℝ) + 1) * (2 * (g * D)) := by
        gcongr 1
        · exact (lt_add_one _).le
        · linarith [(div_le_iff₀' hg).mp gd]
      _ = _ := by dsimp only [g]; field_simp
  · linarith [mul_le_mul_of_nonneg_left t₂ jp₀, mul_le_mul_of_nonneg_right jg d]

private lemma analytic_of_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {z : ℂ}
    (h : AnalyticAt ℂ (fun w => F (w + z)) 0) : AnalyticAt ℂ F z := by
  have h' : AnalyticAt ℂ (fun w => F (w + z)) (z - z) := by simpa using h
  have := h'.comp (f := (· - z)) (analyticAt_id.sub analyticAt_const)
  simpa [Function.comp_def] using this

private lemma clarity (seam : Seam) : Clarity := by
  intro A I _ _ _ B m V a L σ s compact surf n α β hα hβ
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨S₀, hs₀⟩
  · refine ⟨1, one_pos, fun _ _ => ⟨1, one_pos, Eventually.of_forall ?_⟩⟩
    exact fun _ _ h => h.elim
  obtain ⟨C, seam⟩ := seam m V a σ (surf S₀ hs₀).ready
  obtain ⟨H, hH, r, hr, ctrl⟩ := controlled compact surf n α hβ
  refine ⟨2*H + 2, by positivity, ?_⟩
  intro ρ N hρ hN
  have spos : 0 < ρ / 2^n := by positivity
  obtain ⟨J, hJ, frac⟩ := fraction spos hα C H (N + H + n * (H + 1))
  obtain ⟨δ, hδ, small⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact.prod isCompact_univ).uniformContinuousOn_of_continuous
      (tint_cont (mesh a.e)).continuousOn) (r * exp (-J)) (by positivity)
  refine ⟨δ/2, by positivity, ?_⟩
  filter_upwards [frac, eventually_ge_atTop 1] with D ft hd S hs X _ _ g hg
  obtain ⟨t, t₁, t₂⟩ := ft
  let u := tint (mesh a.e) S
  have base θ := ctrl S hs θ (u θ) ((dist_self _).trans_le hr.le)
  refine splice_clarified hH hρ hN hd (fun θ => (base θ).2 D hd) ?_ hg
  intro θ φ near Y _ _ M node
  have disp : dist (u θ) (u φ) ≤ r * exp (-J) := by
    refine (small (S,θ) ⟨hs, trivial⟩ (S,φ) ⟨hs, trivial⟩ ?_).le
    simpa [Prod.dist_eq, hδ] using near.trans_lt (half_lt_self hδ)
  refine (line_loss (fun w => evalM σ w M) hJ disp ?_ t ?_).mono le_rfl t₂
  · intro γ z ha hz
    obtain ⟨⟨_, _, b⟩, holds⟩ := ctrl S hs θ (γ z) hz
    refine ⟨analytic_of_shift ?_, (holds D hd (.seed node)).2⟩
    cases node with | step j τ _ _ hx hy p q =>
    obtain ⟨_, _, inc⟩ := seam (γ z) b j hx hy p q τ _ _ 0
    have ga : AnalyticAt ℂ (fun w => γ (w+z)) 0 := by
      exact AnalyticAt.comp (f := (· + z)) (by simpa) (analyticAt_id.add analyticAt_const)
    exact (inc _ (by simp) ga).1
  · intro γ γ₀ ga z
    obtain ⟨_, _, b⟩ := (base θ).1
    cases node with | @step j Y _ _ τ d l lower _ _ _ hx hy p q =>
    obtain ⟨_, _, inc⟩ := seam (u θ) b j hx hy p q τ d l t
    refine le_trans (Nat.cast_le.mpr ((inc γ γ₀ ga).2.2 z)) ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [mul_comm _ (d:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (t₁.trans (mul_le_mul_of_nonneg_left lower spos.le)) (by positivity)

end Clear

public theorem Clarity.of_prerequisites (seam : Seam) : Clarity := Clear.clarity seam

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
