module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixModificationProof

/-!
# Price tags

Off-node modification costs via pressure, recording factors.
Also a global bill estimate for failures, by growth of G.
-/

@[expose] public section
noncomputable section

open Metric Set
open scoped Matrix Matrix.Norms.Elementwise UpperHalfPlane BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Real

section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Mat I} {a b : ℝ}

lemma Bill.mono (h : Bill A a) (le : a ≤ b) : Bill A b :=
  let ⟨r,g,c⟩ := h; ⟨r,g,c.trans le⟩

lemma Bill.left {U} (h : Bill A a) (u : U ∈ unitary (Mat I)) : Bill (U * A) a :=
  let ⟨r,g,c⟩ := h; ⟨r,g.left u,c⟩

omit [DecidableEq I] in
lemma Tab.mono {f : I → Mat J} (h : Tab f a) (le : a ≤ b) : Tab f b :=
  let ⟨d,g,c⟩ := h; ⟨d,g,c.trans le⟩

lemma bill_abs [Nonempty I] {t} (h : ∃ r, Receipt A r ∧ ∀ i, |r i| ≤ t) : Bill A (t^2) :=
  let ⟨r,g,b⟩ := h
  ⟨r,g,Finset.expect_le Finset.univ_nonempty (fun i _ => sq_le_sq.mpr ((b i).trans (le_abs_self _)))⟩

end

def Clip (A : Mat Bool) (x : ℝ) := ∀ i j, ‖A i j‖ ≤ exp x

namespace Clip

variable {A B : Mat Bool} {x y : ℝ}

lemma mono (h : Clip A x) (le : x ≤ y) : Clip A y :=
  fun i j => (h i j).trans (exp_le_exp.mpr le)

lemma diagonal {d} (h : ∀ i : Bool, ‖d i‖ ≤ exp x) : Clip (Matrix.diagonal d) x := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h _
  · simp [(exp_pos _).le]

lemma one : Clip 1 0 := by
  rw [← Matrix.diagonal_one]
  exact diagonal (by simp)

lemma mul (h : Clip A x) (g : Clip B y) : Clip (A * B) (1 + x + y) := by
  intro i j
  have b k : ‖A i k * B k j‖ ≤ exp (x+y) := by
    rw [norm_mul,exp_add]
    exact mul_le_mul (h ..) (g ..) (norm_nonneg _) (exp_pos _).le
  rw [Matrix.mul_apply,Fintype.sum_bool,add_assoc,exp_add]
  exact (norm_add_le ..).trans ((add_le_add (b true) (b false)).trans (by
    rw [← two_mul]
    gcongr
    linarith [add_one_le_exp 1]))

lemma receipt (h : Clip A x) (u : IsUnit A) (d : -y ≤ log ‖A.det‖) (p : 0 ≤ y) {t}
    (le : x + log 4 + y ≤ t) :
    ∃ r, Receipt A r ∧ ∀ i, |r i| ≤ t := by
  obtain ⟨r,g⟩ := exists_receipt u
  exact ⟨r,g,fun i => (g.bound h d p i).trans le⟩

end Clip

lemma Selector.clip {τ a F D} (h : Selector τ a F D) (d : 1 ≤ D)
    (z) {c : ℂ} (hc : ‖c‖ ≤ D) {i j} (ne : i ≠ j) :
    Clip (Matrix.transvection i j (c * F z)) (2*D*cloth z) := by
  have b : ‖c * F z‖ ≤ exp (2*D*cloth z) := by
    rw [norm_mul, mul_assoc, two_mul, exp_add]
    apply mul_le_mul _ (h.growth z) (norm_nonneg _) (exp_pos _).le
    nlinarith [cloth_one z,add_one_le_exp (D * cloth z)]
  have q : 1 ≤ exp (2*D*cloth z) := one_le_exp (by have := cloth_pos z; positivity)
  intro k r
  simp [Matrix.transvection,Matrix.single_apply,Matrix.one_apply]
  split_ifs
  · grind
  · simpa using q
  · simpa using b
  · simp [(exp_pos _).le]

namespace Level

variable {l : Level} {τ : ℍ} {w : l.Half} {L : List l.Stitch}
  {F : Cell → ℕ → ℂ → ℂ} {G : l.A → ℂ → Mat Bool} {ζ : l.F → ℂ}
  {D C T k q : ℝ}

lemma shear_unit {i j : Bool} (ne : i ≠ j) (x : ℂ) : IsUnit (Matrix.transvection i j x) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transvection_of_ne _ _ ne]
  exact isUnit_one

lemma basket_unit (u : ∀ p f, IsUnit (G p (ζ f))) : IsUnit (l.basket G ζ) :=
  Pi.isUnit_iff.mpr (fun f => (unit_of_unitary l.wave_unitary).mul (ctrl_unit fun p => u p f))

lemma test_unit {d : l.F → Bool → ℂ} (h : ∀ f j, d f j ≠ 0) : IsUnit (l.test d) := by
  refine Pi.isUnit_iff.mpr (fun f => ?_)
  rw [test, Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
  exact (Finset.prod_ne_zero_iff.mpr (by intro i _; dsimp only; split <;> simp [h])).isUnit

/-! ## Invoice identity -/

def coat (l : Level) (p : l.A) (d : Bool → ℂ) : Mat Bool :=
  Matrix.diagonal (fun j => if p = 0 then 1 else d j)

lemma coat_zero (l : Level) (d) : l.coat 0 d = 1 := by simp [coat]

lemma coat_active {p : l.A} (hp : p ≠ 0) (d) : l.coat p d = Matrix.diagonal d := by simp [coat,hp]

lemma coat_scalar (l : Level) (p) (x) :
    l.coat p (fun _ => x) = (if p = 0 then 1 else x) • (1 : Mat Bool) := by
  ext
  simp [coat,Matrix.diagonal_apply,Matrix.one_apply]

lemma test_eq (l : Level) (d f) : l.test d f = ctrl (fun p => l.coat p (d f)) :=
  by rw [test,ctrl_diagonal]; rfl

def pre (τ z) (_ : Bool) := theta τ z ^ 2
def post (τ z) (i : Bool) := if i then 1 else (shell τ z)⁻¹

lemma repair (h : Patch τ w D L F) (g : Patched τ w L F G) (p) {z}
    (hz : z ∉ seeds τ) :
    G p z = l.old τ w p z * l.coat p (pre τ z) * meld L p F z * l.coat p (post τ z) := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp [g.zero,old_zero,coat_zero,meld_zero h.zero]
  unfold pre
  rw [coat_scalar, ite_eq_right hp, mul_smul_comm, mul_one,
    ← l.clear_eq _ _ hp (theta_ne hz), g.split hp z, coat_active hp, mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have e : (fun i => (if i then 1 else shell τ z) * post τ z i) = (fun _ => 1) := by
    funext i
    cases i <;> simp [post,(shell_zero ..).not.mpr hz]
  rw [e, Matrix.diagonal_one,mul_one]

lemma pins (L : List l.Stitch) (F ζ f) :
    (L.map (l.pin F ζ)).prod f = ctrl (fun p => meld L p F (ζ f)) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,meld,Pi.one_apply]
    ext ⟨p,i⟩ ⟨q,j⟩ : 1
    simp [ctrl_apply,Matrix.one_apply,ite_and]
  | cons s L ih =>
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,ih,pin,ctrl_mul]
    simp_rw [meld_cons]

lemma invoice (h : Patch τ w D L F) (g : Patched τ w L F G) (hz : ∀ f, ζ f ∉ seeds τ) :
    l.basket G ζ =
      l.basket (l.old τ w) ζ * l.test (l.starter τ ζ) *
        (L.map (l.pin F ζ)).prod * l.test (l.hem τ ζ) := by
  funext f
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,basket,basket,test_eq,test_eq,pins,
    mul_assoc l.wave,ctrl_mul,mul_assoc l.wave,ctrl_mul,mul_assoc l.wave,ctrl_mul]
  exact congrArg (fun x => l.wave * ctrl x) (funext fun p => repair h g p (hz f))

/-! ## Price -/

lemma pressure_ge (hc : 1 ≤ C) (hk : 1 ≤ k) : C ≤ l.pressure τ ζ k C :=
  le_add_of_nonneg_right (by positivity)

lemma pressure_sq (hc : 1 ≤ C) (hk : 1 ≤ k) :
    (𝔼 f, (C * load τ (ζ f))^2) ≤ (l.pressure τ ζ k C * k)^2 := by
  rw [pressure,add_mul,div_mul_cancel₀ _ (by positivity : k ≠ 0)]
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (by positivity) (sqrt_nonneg _))
    (le_add_of_nonneg_left (by positivity)) 2)
  simp_rw [mul_pow, ← Finset.mul_expect]
  exact le_of_eq (by rw [sq_sqrt (by positivity)])

lemma fee (c : Calm τ T) {z} (hz : z ∉ seeds τ) {d} (hd : d = pre τ z ∨ d = post τ z) (i) :
    d i ≠ 0 ∧ |log ‖d i‖| ≤ 6*T*load τ z := by
  have m := load_pos τ z
  have p := c.pos
  rcases hd with rfl|rfl
  · obtain ⟨n,b⟩ := c.cost hz _ (.inl rfl)
    rw [pre,norm_pow,log_pow,abs_mul]
    exact ⟨pow_ne_zero _ n, by norm_num; linarith⟩
  · obtain ⟨n,b⟩ := c.cost hz _ (.inr rfl)
    unfold post
    split
    · simp; positivity
    · rw [norm_inv,log_inv,abs_neg]
      exact ⟨inv_ne_zero n,b.trans (by gcongr; norm_num)⟩

lemma Test.factor {d} (h : l.Test d k q) (C) : IsUnit (l.test d) ∧ l.Factor k C q (l.test d) :=
  ⟨h.unit,.diag d h.ne h.bound⟩

lemma tags (h : Patch τ w D L F) (g : Patched τ w L F G) (d : 1 ≤ D)
    (c : Calm τ T) (hz : ∀ f, ζ f ∉ seeds τ)
    (test : 6*T ≤ C) (shear : 2*D + 4 ≤ C) (hk : 1 ≤ k) :
    l.Tags τ w D L F G ζ k C (l.pressure τ ζ k C) := by
  have hc : 1 ≤ C := by linarith
  have ps := pressure_sq (ζ := ζ) (τ := τ) hc hk
  refine (fun tests sh => (show l.Tags τ w D L F G ζ k C (l.pressure τ ζ k C)
    from ⟨?_,invoice h g hz,tests,sh⟩)) ?_ ?_
  · refine ⟨hc.trans (pressure_ge hc hk),basket_unit (fun p f => l.old_unit τ w p (hz f)),
      l.test (l.starter τ ζ) :: ((L.map (l.pin F ζ)) ++ [l.test (l.hem τ ζ)]), ?_, ?_, ?_⟩
    · simp; linarith [h.length]
    · intro x m
      simp at m
      rcases m with rfl|⟨s,m,rfl⟩|rfl
      · exact (tests _ (.inl rfl)).1.factor C
      · obtain ⟨a,e,u,t,_⟩ := sh s m
        exact ⟨u,by rw [e]; exact .shear _ _ s.edge _ _ a t⟩
      · exact (tests _ (.inr rfl)).1.factor C
    · simp [invoice h g hz,mul_assoc]
  · intro r hr
    have a (f j) := fee c (hz f)
      (d := r f) (by rcases hr with rfl|rfl; exact .inl rfl; exact .inr rfl) j
    have b (f j) := (a f j).2.trans (mul_le_mul_of_nonneg_right test (load_pos _ _).le)
    have n := fun f j => (a f j).1
    exact ⟨⟨n,fun j => le_trans (Finset.expect_le_expect (fun f _ =>
      sq_le_sq.mpr ((b f j).trans (le_abs_self _)))) ps,test_unit n⟩,b⟩
  · intro s m a A
    have p : 0 < D := by positivity
    have n := Complex.norm_of_nonneg p.le
    have r (f) : ∃ r, Receipt (A f) r ∧ ∀ i, |r i| ≤ C * load τ (ζ f) := by
      refine ((h.select s m).clip d _ n.le s.edge).receipt (shear_unit s.edge _)
        (by rw [Matrix.det_transvection_of_ne _ _ s.edge]; simp) (le_refl 0) ?_
      calc
        _ ≤ (2*D+4) * cloth (ζ f) := by
          linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),cloth_one (ζ f)]
        _ ≤ _ := mul_le_mul shear (cloth_load ..) (cloth_pos _).le (by positivity)
    refine ⟨fun x => ?_, ?_, Pi.isUnit_iff.mpr (fun _ => ctrl_unit (fun _ => shear_unit s.edge _)),
      ⟨_, fun f => bill_abs (r f), ps⟩,r⟩
    · rw [norm_div,n,div_le_one p]
      exact h.bounds s m x
    · funext f
      exact congrArg ctrl (funext fun x => by
        dsimp only [a,Dye.paint]
        rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')])

lemma stand (K : Set ℍ) (hK : IsCompact K) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C, 1 ≤ C ∧
      ∀ τ ∈ K, ∀ (l : Level) {w : l.Half} {L F G}, Patch τ w D L F → Patched τ w L F G →
      ∀ ζ, (∀ f, ζ f ∉ seeds τ) → ∀ k, 1 ≤ k →
        l.Tags τ w D L F G ζ k C (l.pressure τ ζ k C) := by
  obtain ⟨T,t,c⟩ := calm hK
  exact ⟨max (6*T) (2*D+4),le_max_of_le_left (by linarith),fun τ hτ _ _ _ _ _ h g _ hz _ =>
    tags h g hD (c τ hτ) hz (le_max_left ..) (le_max_right ..)⟩

/-! ## Global bill -/

lemma meld_clip (h : Patch τ w D L F) (d : 1 ≤ D) (p z) :
    Clip (meld L p F z) (D * (1 + 2*D*cloth z)) := by
  have aux (L' : List l.Stitch) (sub : L' ⊆ L) : Clip (meld L' p F z)
      (L'.length * (1 + 2*D*cloth z)) := by
    induction L' with
    | nil => simpa [meld] using Clip.one
    | cons s L' ih =>
      rw [meld_cons]
      exact (((h.select s (sub (by simp))).clip d z (h.bounds s (sub (by simp)) p) s.edge).mul
        (ih (fun _ m => sub (List.mem_cons_of_mem _ m)))).mono (by simp; linarith)
  exact (aux L (fun _ => id)).mono (mul_le_mul_of_nonneg_right h.length
    (by have := cloth_pos z; positivity))

lemma coat_clip (c : Calm τ T) {z} (hz : z ∉ seeds τ)
    {d} (hd : d = pre τ z ∨ d = post τ z) (p : l.A) :
    Clip (l.coat p d) (6*T*load τ z) := by
  rcases eq_or_ne p 0 with rfl|hp
  · rw [coat_zero]
    exact Clip.one.mono (by have := c.pos; have := load_pos τ z; positivity)
  rw [coat_active hp]
  exact Clip.diagonal fun i =>
    (log_le_iff_le_exp (norm_pos_iff.mpr (fee c hz hd i).1)).mp
      (abs_le.mp (fee c hz hd i).2).2

lemma old_clip (c : Calm τ T) {z} (hz : z ∉ seeds τ) (w : l.Half) (p) :
    Clip (l.old τ w p z) (7*T*load τ z) := by
  rcases eq_or_ne p 0 with rfl|hp
  · rw [old_zero]
    exact Clip.one.mono (by have := c.pos; have := load_pos τ z; positivity)
  obtain ⟨v,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
  rw [old_Z,block,ite_eq_right hp]
  apply Clip.mono (c.entries ((c.gap_strain hz).trans (Chop.through v).1) _)
  rw [load_eq]
  nlinarith [c.one,strain_nn τ (Z τ v),cloth_one (Z τ v)]

lemma outer_clip (c : Calm τ T) (d : 1 ≤ D)
    (h : Patch τ w D L F) (g : Patched τ w L F G)
    {z} (hz : z ∉ seeds τ) (p) :
    Clip (G p z) ((19*T + 3 + D*(1+2*D)) * load τ z) := by
  rw [repair h g p hz]
  apply ((((old_clip c hz w p).mul (coat_clip c hz (.inl rfl) p)).mul
    (meld_clip h d p z)).mul (coat_clip c hz (.inr rfl) p)).mono
  have : D * (1 + 2*D*cloth z) ≤ D * ((1+2*D)*load τ z) := by
    rw [add_mul 1,one_mul]
    gcongr
    · exact load_one ..
    · exact cloth_load ..
  linarith [load_one τ z]

def bias (T D : ℝ) := (19*T + 3 + D*(1+2*D)) * (1+4*T)

lemma bias_nn (t : 1 ≤ T) (d : 1 ≤ D) : 0 ≤ bias T D := by unfold bias; positivity

lemma global_clip (c : Calm τ T) (d : 1 ≤ D)
    (h : Patch τ w D L F) (g : Patched τ w L F G)
    (p z) : Clip (G p z) (9*bias T D*cloth z) := by
  intro i j
  rw [← one_mul (exp _)]
  refine c.remedy (bias_nn c.one d) zero_le_one
    (fun z => OAI.Analysis.DifferentiableAt.matrix_apply (g.entire p z) i j)
    (fun z hz => ?_) z
  have hz' := inf_pos.mpr ((pad_pos c.one).trans_le hz)
  have t := c.pos
  have s : strain τ z ≤ 4*T := by
    refine strain_le (by positivity) (le_trans ?_ hz)
    rw [pad,one_div,exp_neg]
    gcongr; linarith [add_one_le_exp (4*T)]
  rw [one_mul]
  refine (outer_clip c d h g hz' p i j).trans (exp_le_exp.mpr ?_)
  rw [bias,mul_assoc,load_eq]
  gcongr
  nlinarith [cloth_one z]

lemma bank_sq {I : Type} [Fintype I] [Nonempty I]
    {x : I → ℝ} (b : (𝔼 i, x i ^ 2) ≤ sea 2) {A} (a : 0 ≤ A) :
    (𝔼 i, (A + x i)^2) ≤ (2*(A + √(sea 2)))^2 := calc
  _ ≤ 𝔼 i, 2 * (A^2 + x i ^ 2) := Finset.expect_le_expect fun i _ => by
    nlinarith [sq_nonneg (A - x i)]
  _ ≤ _ := by
    rw [← Finset.mul_expect, Finset.expect_add_distrib,Fintype.expect_const]
    nlinarith [sea_pos 2,sqrt_nonneg (sea 2),sq_sqrt (sea_pos 2).le]

lemma hot_bill {A} (a : 0 ≤ A) {f : l.A → Mat Bool} (h : ∀ p, Bill (f p) ((A + l.cold p)^2)) :
    Bill (l.wave * ctrl f) ((2*(A + √(sea 2)))^2) :=
  (bill_ctrl ⟨_,h,bank_sq (l.cold_moment 2) a⟩).left l.wave_unitary

lemma det_cost (c : Calm τ T) (g : Patched τ w L F G) (p z) :
    -(4*T + l.cold p) ≤ log ‖(G p z).det‖ := by
  have t := c.pos
  have b : 0 ≤ l.cold p := abs_nonneg _
  rcases eq_or_ne p 0 with rfl|hp
  · simp [g.zero]; linarith
  have m := l.cold_le w hp
  have a := (abs_le.mp (c.odd m b)).1
  have n := (exp_pos _).trans_le (c.pole m)
  rw [g.det_band hp,band,norm_mul,norm_pow,
    log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (eta_ne _))) n.ne', log_pow]
  push_cast
  linarith [(abs_le.mp c.eta).1]

def strap (T D : ℝ) := 2*(9*bias T D + 4 + 4*T + √(sea 2))

lemma strap_one (t : 1 ≤ T) (d : 1 ≤ D) : 1 ≤ strap T D := by
  unfold strap
  linarith [bias_nn t d,sqrt_nonneg (sea 2)]

lemma global_bill (c : Calm τ T) (d : 1 ≤ D)
    (h : Patch τ w D L F) (g : Patched τ w L F G) (z) :
    Bill (l.wave * ctrl (fun p => G p z)) ((strap T D * cloth z)^2) := by
  have b := bias_nn c.one d
  have t := c.pos
  have cp := cloth_pos z
  let A := 9*bias T D*cloth z + 4 + 4*T
  refine (hot_bill (A := A) (by unfold A; positivity) (fun p => ?_)).mono ?_
  · exact bill_abs ((global_clip c d h g p z).receipt (g.unit p z) (det_cost c g p z)
      (add_nonneg (by positivity) (abs_nonneg _)) (by
        unfold A; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]))
  · unfold A strap
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [cloth_one z,sqrt_nonneg (sea 2)]

/-! ## Failure cost -/

lemma slide_zero (l : Level) : l.slide 0 = 1 := by
  funext f
  rw [slide, Pi.zero_apply,neg_zero, Pi.one_apply]
  have : l.addA 0 = 1 := by ext <;> simp [addA,red]
  rw [this,map_one]

def rootMeanCost (l : Level) (ζ : l.F → ℂ) := Real.sqrt (𝔼 f, cloth (ζ f)^2)

lemma failure (c : Calm τ T) (d : 1 ≤ D)
    (h : Patch τ w D L F) (g : Patched τ w L F G)
    (hk : 1 ≤ k) (hc : 1 ≤ C)
    (one : 1 ≤ q) (high : √(log l.M) ≤ q)
    (hq : strap T D * l.rootMeanCost ζ / k ≤ q) :
    l.Morph k C q (l.slide 0) (l.basket G ζ) := by
  rw [slide_zero]
  refine ⟨one,isUnit_one,[l.basket G ζ], by simpa, ?_, by simp⟩
  intro x m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨basket_unit (fun _ _ => g.unit ..), .anarch _ ⟨_,fun _ => global_bill c d h g _,?_⟩ high⟩
  rw [rootMeanCost, div_le_iff₀ (by positivity : 0 < k)] at hq
  have := strap_one c.one d
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by positivity) (sqrt_nonneg _)) hq 2)
  rw [mul_pow,sq_sqrt (by positivity), Finset.mul_expect]
  simp only [mul_pow,le_refl]

/-! ## Manipulating bills -/

lemma Factor.mono {A} (h : l.Factor k C q A)
    (hk : 0 ≤ k) (hc : 1 ≤ C) (hq : 1 ≤ q) (le : C ≤ D) (pay : q ≤ T)
    (radius : holeRadius 2 k < D⁻¹) :
    l.Factor k D T A := by
  have sq : (q*k)^2 ≤ (T*k)^2 := by gcongr
  cases h with
  | hot B b => exact .hot B (b.mono sq)
  | diag d n b => exact .diag d n (fun _ => (b _).trans sq)
  | shear i j n c a u b => exact .shear i j n c a u (b.mono sq)
  | tiny g holo z det b δ s =>
    have sub : ball (0:ℂ) D⁻¹ ⊆ ball 0 C⁻¹ := ball_subset_ball (by gcongr)
    exact .tiny g (fun p => (holo p).mono sub) z
      (fun p x m => det p x (sub m)) (fun p x m i j => (b p x (sub m) i j).trans le)
      δ s radius
  | anarch A b high => exact .anarch A (b.mono sq) (high.trans pay)

lemma Morph.mono {A B} (h : l.Morph k C q A B) (hk : 1 ≤ k) (hc : 1 ≤ C)
    (le : C ≤ D) (pay : q ≤ T) (radius : holeRadius 2 k < D⁻¹) :
    l.Morph k D T A B := by
  obtain ⟨q1,u,L,len,g,e⟩ := h
  exact ⟨q1.trans pay,u,L,len.trans le,fun x m =>
    ⟨(g x m).1,(g x m).2.mono (by positivity) hc q1 le pay radius⟩, e⟩

lemma Morph.combine {x y z C₂ q₂}
    (a : l.Morph k C q x y) (b : l.Morph k C₂ q₂ y z)
    (hk : 1 ≤ k) (hc : 1 ≤ C) (hc₂ : 1 ≤ C₂) (le : C + C₂ ≤ D)
    (pay : q ≤ T) (pay₂ : q₂ ≤ T) (radius : holeRadius 2 k < D⁻¹) :
    l.Morph k D T x z := by
  obtain ⟨q1,u,L,la,f,rfl⟩ := a
  obtain ⟨q2,-,M,lb,g,rfl⟩ := b
  refine ⟨q1.trans pay,u,L ++ M,
    by simpa using (add_le_add la lb).trans le, ?_, by simp [mul_assoc]⟩
  intro p m
  rcases List.mem_append.mp m with m|m
  · exact ⟨(f p m).1,(f p m).2.mono (by positivity) hc q1 (by linarith) pay radius⟩
  · exact ⟨(g p m).1,(g p m).2.mono (by positivity) hc₂ q2 (by linarith) pay₂ radius⟩

end Level

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
