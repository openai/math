module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Goal
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Rank

/-!
# Linear-cost p-adic approximation

Filtered product trick: to multiply approximations at level m, telescope
the first approximation at levels i+1 and use the second at level m-i
on that increment only. Thus the cost coefficient of m doesn't double.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries CongruenceSubgroup

structure Gauge where
  v : AbsoluteValue ℂ ℝ
  p : Nat.Primes
  hv : IsNonarchimedean v
  hp : v p.val = (p.val:ℝ)⁻¹
  N : ℕ
  D : ℕ
  L : ℕ
  C : ℕ
  hN : 0 < N
  hD : 0 < D
  hL : L ≠ 0
  hC : 1 ≤ C

namespace Gauge

variable (g : Gauge)

/-- Family indexed by points `u n = 1 + D*n`. -/
abbrev Tube := ℕ → PowerSeries ℂ

def u (n : ℕ) := 1 + g.D * n

def scale (w : ℕ) : PowerSeries ℂ →ₗ[ℂ] Tube where
  toFun f i := (g.u i : ℂ)^w • f
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

def piece (w : ℕ) : Submodule ℂ Tube :=
  (qm g.N w).map (g.scale w)

def span (d : ℕ) : Submodule ℂ Tube :=
  (Finset.range (d+1)).sup g.piece

lemma scale_apply (w : ℕ) (f : PowerSeries ℂ) (i : ℕ) :
    g.scale w f i = (g.u i : ℂ)^w • f := rfl

lemma scale_mul (v w : ℕ) (f h : PowerSeries ℂ) :
    g.scale (v+w) (f*h) = g.scale v f * g.scale w h := by
  funext i
  rw [Pi.mul_apply, scale_apply, scale_apply, scale_apply, pow_add, smul_mul_assoc,
    mul_smul_comm, mul_smul]

variable {g} {d e w m n : ℕ} {f : PowerSeries ℂ} {x y : Tube}

lemma scale_mem (hf : f ∈ qm g.N w) (hle : w ≤ d) :
    g.scale w f ∈ g.span d :=
  (Finset.le_sup (f := g.piece) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))) ⟨_,hf,rfl⟩

lemma span_le {S : Submodule ℂ Tube}
    (h : ∀ w ≤ d, ∀ f ∈ qm g.N w, g.scale w f ∈ S) :
    g.span d ≤ S := by
  apply Finset.sup_le
  rintro w hw _ ⟨f,hf,rfl⟩
  exact h w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)) f hf

lemma span_mono (h : d ≤ e) : g.span d ≤ g.span e :=
  span_le fun _ hw _ hf => scale_mem hf (hw.trans h)

lemma span_mul (hx : x ∈ g.span d) (hy : y ∈ g.span e) :
    x*y ∈ g.span (d+e) := by
  refine span_le (S := (g.span (d+e)).comap (LinearMap.mulRight ℂ y)) ?_ hx
  intro v hv f hf
  refine span_le (S := (g.span (d+e)).comap (LinearMap.mulLeft ℂ (g.scale v f))) ?_ hy
  intro w hw h hh
  change g.scale v f * g.scale w h ∈ g.span _
  rw [← scale_mul]
  exact scale_mem (qm_mul hf hh) (Nat.add_le_add hv hw)

lemma span_thin (g : Gauge) (d : ℕ) :
    Thin (g.span d) ((indexCost Γ(g.N) + 1) * (d+1)^3) := by
  have : NeZero g.N := ⟨g.hN.ne'⟩
  rw [pow_succ, sq, ← mul_assoc, ← mul_assoc]
  conv_rhs => rhs; rw [← Finset.card_range (d+1)]
  apply Thin.finSup
  intro i hi
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((thin_qm g.N i).map _).mono (Nat.mul_le_mul ?_ (by omega))
  nlinarith

def radius (g : Gauge) (m : ℕ) := (g.p.val : ℝ)⁻¹^m

lemma radius_nonneg : 0 ≤ g.radius m := by unfold radius; positivity

def ball (g : Gauge) (m : ℕ) : AddSubgroup ℂ where
  carrier := {z | g.v z ≤ g.radius m}
  zero_mem' := by simp [radius_nonneg]
  add_mem' ha hb := (g.hv _ _).trans (max_le ha hb)
  neg_mem' ha := (g.v.map_neg _).trans_le ha

lemma mem_ball {z : ℂ} : z ∈ g.ball m ↔ g.v z ≤ g.radius m := Iff.rfl

lemma ball_int (g : Gauge) (z : ℤ) : (z:ℂ) ∈ g.ball 0 := by
  simpa using (g.ball 0).zsmul_mem (show (1:ℂ) ∈ g.ball 0 by simp [mem_ball,radius]) z

lemma ball_mul {a b} (ha : a ∈ g.ball m) (hb : b ∈ g.ball n) :
    a * b ∈ g.ball (m+n) := by
  rw [mem_ball, map_mul, radius, pow_add]
  exact mul_le_mul ha hb (g.v.nonneg _) radius_nonneg

def ideal (g : Gauge) (m : ℕ) : AddSubgroup Tube where
  carrier := {x | ∀ i n, coeff n (x i) ∈ g.ball m}
  zero_mem' := by simp
  add_mem' hx hy i n := by
    rw [Pi.add_apply,map_add]
    exact (g.ball m).add_mem (hx i n) (hy i n)
  neg_mem' hx i n := by
    rw [Pi.neg_apply,map_neg]
    exact (g.ball m).neg_mem (hx i n)

lemma ideal_mul (hx : x ∈ g.ideal m) (hy : y ∈ g.ideal n) :
    x*y ∈ g.ideal (m+n) := by
  intro i j
  rw [Pi.mul_apply, coeff_mul]
  exact sum_mem fun _ _ => ball_mul (hx _ _) (hy _ _)

lemma pp (g : Gauge) : (1:ℝ) < g.p.val := by exact_mod_cast g.p.property.one_lt

lemma ideal_anti (h : n ≤ m) : g.ideal m ≤ g.ideal n :=
  fun _ hx i j => mem_ball.mpr ((mem_ball.mp (hx i j)).trans
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ g.pp.le) h))

def budget (g : Gauge) (d : ℕ) : AddSubgroup Tube where
  carrier := {x | x ∈ g.ideal 0 ∧
    ∀ m, ∃ X ∈ g.span (g.C * (d+m)), x - X ∈ g.ideal (m+1)}
  zero_mem' := ⟨zero_mem _, fun _ => ⟨0,zero_mem _,by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    refine ⟨add_mem hx hy, fun m => ?_⟩
    obtain ⟨X,hX,kX⟩ := fx m
    obtain ⟨Y,hY,kY⟩ := fy m
    exact ⟨X+Y,add_mem hX hY,by rw [add_sub_add_comm]; exact add_mem kX kY⟩
  neg_mem' := by
    rintro _ ⟨hx,fx⟩
    refine ⟨neg_mem hx, fun m => ?_⟩
    obtain ⟨X,hX,kX⟩ := fx m
    exact ⟨-X,neg_mem hX,by rw [← neg_sub']; exact neg_mem kX⟩

lemma budget_mono (h : d ≤ e) : g.budget d ≤ g.budget e :=
  fun _ hx => ⟨hx.1, fun m =>
    let ⟨X,hX,kX⟩ := hx.2 m; ⟨X,span_mono (by gcongr) hX,kX⟩⟩

lemma budget_mem (h : x ∈ g.ideal 0) (hx : x ∈ g.span d) : x ∈ g.budget d :=
  ⟨h, fun m => ⟨x,span_mono (by nlinarith [g.hC]) hx,by simp⟩⟩

lemma budget_mul (hx : x ∈ g.budget d) (hy : y ∈ g.budget e) :
    x * y ∈ g.budget (d+e) := by
  refine ⟨ideal_mul hx.1 hy.1, fun m => ?_⟩
  let T := g.span (g.C * (d+e+m))
  let R := g.ideal (m+1)
  have piece (i) (hi : i ≤ m) (X) (hX : X ∈ g.span (g.C * (d+i)))
      (kX : X ∈ g.ideal i) :
      ∃ Z ∈ T, X*y - Z ∈ R := by
    obtain ⟨Y,hY,kY⟩ := hy.2 (m-i)
    refine ⟨X*Y,span_mono (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)) (span_mul hX hY),?_⟩
    rw [← mul_sub]
    exact ideal_anti (by omega) (ideal_mul kX kY)
  choose X hX kX using hx.2
  have step (i) (hi : i ≤ m) : ∃ Z ∈ T, X i * y - Z ∈ R := by
    induction i with
    | zero =>
      refine piece 0 hi _ (hX 0) ?_
      simpa using sub_mem hx.1 (ideal_anti (Nat.zero_le _) (kX 0))
    | succ i ih =>
      obtain ⟨A,hA,kA⟩ := ih (by omega)
      obtain ⟨B,hB,kB⟩ := piece _ hi _ (sub_mem (hX _) (span_mono (by gcongr; omega) (hX i)))
        (by simpa using sub_mem (kX i) (ideal_anti (Nat.le_succ _) (kX (i+1))))
      refine ⟨A+B,add_mem hA hB,?_⟩
      rw [sub_mul] at kB
      convert add_mem kA kB using 1
      abel
  obtain ⟨Z,hZ,kZ⟩ := step m le_rfl
  exact ⟨Z,hZ,by simpa [sub_mul] using add_mem (ideal_mul (kX m) hy.1) kZ⟩

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
