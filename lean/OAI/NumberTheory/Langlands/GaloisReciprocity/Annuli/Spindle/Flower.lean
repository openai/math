module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Seam
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.Study.StudyWittOps

/-!
# Caps of regular raw families and analytic garnish
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Study
variable {p : ℕ} [Fact p.Prime]

private def den (p : ℕ) [Fact p.Prime] (n : ℕ) := chip p n n

private lemma den_add (n m) : den p (n + m) = den p n * den p m := by
  rw [den, den, den, chip, chip, chip, pow_add, Nat.cast_add,
    boxBracket_add _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private lemma den_digit (x : Raw p) (n j) :
    (dropIn (den p n) * x).digit j = Tilt.scale p n * x.digit (j - n) := by
  rw [den, chip, map_mul, drop_bracket _ (Nat.cast_nonneg _), map_pow, map_natCast,
    mul_assoc, mul_comm (_ ^ n)]
  rw [Bounded.digit, map_mul, map_pow, map_natCast, Laurent.digit_mul_pow,
    Bounded.digit_toLaurent, digit_orb_zero_mul]

private lemma drop_of (x : Raw p) (h : ∀ i, ‖x.digit i‖ ≤ 1) (g : ∀ i < 0, x.digit i = 0) :
    ∃ y, dropIn y = x := by
  obtain ⟨y, k⟩ := WittVector.exists_digit (p:=p) (R:=unitBall (Fiber p))
    (fun i => ⟨x.digit i, h _⟩)
  refine ⟨y, Bounded.ext_digit ?_⟩
  intro i
  rcases lt_or_ge i 0 with l | l
  · rw [drop_neg _ _ l, g _ l]
  · lift i to ℕ using l
    rw [drop_cast, k]

private lemma clear (x : Raw p) : ∃ n y, dropIn y = dropIn (den p n) * x := by
  obtain ⟨C, hC⟩ := x.digit_bounded
  obtain ⟨b, hb⟩ := x.eventually_digit_zero
  obtain ⟨r, hr⟩ := exists_le_pRad p C
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-r) (-(b:ℝ)))
  refine ⟨n, drop_of _ ?_ ?_⟩
  · intro i
    rw [den_digit, norm_mul, Tilt.norm_scale]
    refine (mul_le_mul_of_nonneg_left ((hC _).trans hr) (pRad_nonneg ..)).trans ?_
    rw [←pRad_add, ←pRad_zero p, pRad_le_pRad]
    push_cast
    linarith [lt_of_le_of_lt (le_max_left ..) hn]
  · intro i hi
    have en : -b < (n:ℤ) := by exact_mod_cast lt_of_le_of_lt (le_max_right ..) hn
    rw [den_digit, hb _ (by omega), mul_zero]

variable {S : Study (Fiber p)} {O : Set (BLine (Fiber p))} {f : Fiber p → Raw p}

private lemma clearReg (h : S.MRegOn O f) : ∃ n g, S.WRegOn O g ∧
    ∀ x ∈ O, ∀ᶠ z in x.cn, dropIn (g z) = dropIn (den p n) * f z := by
  induction h with
  | @atom w h y =>
    obtain ⟨n, a, e⟩ := clear y
    refine ⟨n, _, h.mul (wRegOn_const a), fun _ _ => Eventually.of_forall fun z => ?_⟩
    dsimp only
    rw [map_mul, e, Algebra.smul_def]
    exact mul_left_comm ..
  | add _ _ u v =>
    obtain ⟨n, a, h, e⟩ := u
    obtain ⟨m, b, k, d⟩ := v
    refine ⟨n + m, _, (h.mul (wRegOn_const (den p m))).add
      ((wRegOn_const (den p n)).mul k), fun x hx => ?_⟩
    filter_upwards [e x hx, d x hx] with z l r
    simp only [den_add, map_mul, map_add, l, r]
    ring
  | congr _ eq u =>
    obtain ⟨n, a, h, e⟩ := u
    refine ⟨n, _, h, fun x hx => ?_⟩
    filter_upwards [e x hx, eq x hx] with z l r
    rw [l, r]

private lemma digitReg (h : S.MRegOn O f) (r : O ⊆ S.region) (i : ℕ) :
    S.RegOn O (fun z => (f z).digit i) := by
  obtain ⟨n, g, k, e⟩ := clearReg h
  refine ((regOn_const (Tilt.scale p (-n))).mul (k.digit r (i + n))).congr r (fun x hx => ?_)
  filter_upwards [e x hx] with z l
  rw [Pi.mul_apply, ←drop_cast, l, den_digit, ←mul_assoc, ←Tilt.scale_add]
  simp

lemma capsReg (h : S.MRegOn O f) (r : O ⊆ S.region) {n : ℕ}
    (g : ∀ x ∈ O, ∀ᶠ z in x.cn, Ready n (f z)) :
    S.WRegOn O (fun z => cap n (f z)) := by
  apply wRegOn_sum
  intro i _
  unfold bead
  refine ((digitReg h r i).congr r ?_).teichmuller.mul (wRegOn_const _)

  exact fun x hx => (g x hx).mono fun _ hz => (take_val (hz i)).symm

open Pricing Index Play Digit Costume

variable [Theory] [WittData] {I : Type}

open Studio Matrix
open scoped Matrix.Norms.Elementwise

variable [Fintype I] [DecidableEq I]
variable {n : ℕ} {t : Taper} {a : Aim} {v : ℝ} {c : I → Shade}
variable {M N : Change I (Bath p (a.collar t))}

variable (n t a c) in
def seed (F : Matrix I I (Raw p)) (k) :=
  F *ᵥ embedVec p _ (stake p n t a c k)

def Near (M : Change I (Bath p (a.collar t))) (F : Matrix I I (Raw p)) : Prop :=
  dist (F.map (load _)) M.val ≤ pRad p (2 * t.D)

variable {F : Matrix I I (Raw p)}

private lemma seed_sub (e : Near M F) (k) :
    ship _ (seed n t a c F k) - M.val *ᵥ inlay _ (stake p n t a c k) ∈ lining p I n t a 0 := by
  rw [ship, seed, hub_mulVec, hub_embedVec, ←sub_mulVec]
  rw [Near, dist_eq_norm] at e
  exact error_lands e (stake_mem _)

lemma seed_mem (h : Safe M) (e : Near M F) (k) :
    ship _ (seed n t a c F k) ∈ turned n 0 c M := by
  have g := turned_lower (c:=c) h (seed_sub (n:=n) (c:=c) e k)
  simpa using (turned n 0 c M).add_mem g (roll_mem M (stake_mem k))

variable (n t a c) in
def bulbs (F : Matrix I I (Raw p)) := fun k => caps n (seed n t a c F k)

lemma bulbs_span (h : Safe M) (e : Near M F) :
    turned n 0 c M =
      (Submodule.span (A p) (Set.range (bulbs n t a c F))).map (inlay _) ⊔ lining p I n t a 0 := by
  apply le_antisymm
  · rw [turned, canvas_gen, roll_sup, roll_lining h]
    refine sup_le ?_ le_sup_right
    rw [roll, ←Submodule.map_comp, stakes, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    let x := M.val *ᵥ inlay _ (stake p n t a c k)
    let y := inlay (a.collar t) (bulbs n t a c F k)
    have g : x - y ∈ lining p I n t a 0 := by
      have r := (shell_turned h le_rfl).bare _ (seed_mem (n:=n) (c:=c) h e k)
      simpa [x, y, bulbs] using (lining p I n t a 0).sub_mem r (seed_sub (c:=c) e k)
    exact Submodule.mem_sup.mpr ⟨y, ⟨_, Submodule.subset_span ⟨k, rfl⟩, rfl⟩,
      x - y, g, add_sub_cancel ..⟩
  · refine sup_le ?_ (turned_lower h)
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (shell_turned h le_rfl).caps (seed_mem h e k)

variable (n t a c) in
def flowers (F : Matrix I I (Raw p)) :=
  Sum.elim (bulbs n t a c F) (stake p n t a (fun _ : I => 2))

lemma flowers_span (h : Safe M) (e : Near M F) :
    echo n c M = Submodule.span (A p) (Set.range (fun k => mint n (flowers n t a c F k))) := by
  have r : Set.range (flowers n t a c F) =
      Set.range (bulbs n t a c F) ∪ Set.range (stake p n t a (fun _ : I => 2)) := by
    ext; simp [Set.mem_range, flowers]
  rw [echo, bulbs_span h e, shadow_add, lining, shadow_canvas, ←stakes_pot, stakes,
    ←Submodule.map_sup, ←Submodule.span_union, ←r, Submodule.map_span, ←Set.range_comp]
  rfl

variable {mat : Fiber p → Matrix I I (Raw p)}
variable {turns : Fiber p → Change I (Bath p (a.collar t))}

lemma flowersReg
    (g : ∀ i j, S.MRegOn O (fun z => mat z i j))
    (r : O ⊆ S.region)
    (h : ∀ x ∈ O, ∀ᶠ z in x.cn, Safe (turns z) ∧ Near (turns z) (mat z))
    (k i) : S.WRegOn O (fun z => flowers n t a c (mat z) k i) := by
  cases k with
  | inr => exact wRegOn_const _
  | inl k =>
    refine capsReg (f:=fun z => seed n t a c (mat z) k i) ?_ r ?_
    · unfold seed mulVec dotProduct
      exact mRegOn_sum (fun j _ => (g _ j).mul (mRegOn_const _))
    · intro x hx
      filter_upwards [h x hx] with z e
      exact (shell_turned e.1 le_rfl).ready _ (seed_mem e.1 e.2 k) i

theorem garnish [PeriodAPI] (op : IsOpen O) (r : O ⊆ S.region)
    (g : ∀ i j, S.MRegOn O (fun z => mat z i j))
    (h : ∀ z, BLine.pt z ∈ O → Safe (turns z) ∧ Near (turns z) (mat z))
    (j : ℤ) : Garnished S O (fun z => frobRaw j (echo n c (turns z))) := by
  let cs := fun k z i => boxPhi p j (flowers n t a c (mat z) k i)
  refine ⟨_, inferInstance, fun k z => coin n (cs k z), ?_, ?_⟩
  · intro k
    apply MRegOn.map
    apply mRegOn_pi
    intro i
    apply WRegOn.mRegOn
    apply WRegOn.boxPhi _ r
    refine flowersReg (turns:=turns) g r ?_ k i
    intro x hx
    have q : ∀ᶠ z in x.cn, BLine.pt z ∈ O :=
      mem_comap.mpr ⟨O, op.mem_nhds hx, subset_rfl⟩
    exact q.mono fun z hz => h z hz
  · intro z hz
    dsimp only
    rw [flowers_span (h z hz).1 (h z hz).2, frob_span, Submodule.map_span, ←Set.range_comp]
    rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
