module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Weave
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Crossing
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Restriction to a set of blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C}
variable {I : Type} (S : Split X I) {x y : Flag X} {b : ℝ}

/-- Restrict to a union of blocks. -/
def crop (s : Set I) (x : Flag X) : Flag (S.part s).obj :=
  (S.part s).subScore x

theorem crop_dist (s) (x y : Flag X) :
    dist (crop S s x) (crop S s y) ≤ dist x y := Sb.dist_subScore_le ..

theorem crop_rank (s) (x : Flag X) (t) :
    rk ((crop S s x).ge t) = rk (x.ge t ⊓ S.part s) := by
  rw [crop, Sb.ge_subScore, Sb.rk_pull_incl]

theorem two_parts (s : Set I) :
    ∃ f : I → Bool, s = f ⁻¹' {true} ∧ sᶜ = f ⁻¹' {false} := by
  classical
  exact ⟨fun i => decide (i ∈ s), by ext; simp, by ext; simp⟩

theorem crop_constant (s : Set I) (c) :
    crop S s (.constant c) = .constant c := by
  obtain ⟨f, rfl, -⟩ := two_parts s
  exact (S.map f).loc_constant true c

theorem crop_zero (s : Set I) : crop S s 0 = 0 := crop_constant S s 0

theorem crop_mono (s : Set I) (h : x ≤ y) : crop S s x ≤ crop S s y := by
  intro t
  rw [crop, crop, Sb.ge_subScore, Sb.ge_subScore]
  exact Mor.pull_mono _ (h t)

theorem crop_band (s) (hx : Band b x) : Band b (crop S s x) := by
  have h := crop_mono S s (x := .constant _) (y := x) hx.1
  have g := crop_mono S s (x := x) (y := .constant _) hx.2
  rw [crop_constant] at h g
  exact ⟨h, g⟩

variable {S}

theorem crop_inter (s : Set I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : S.StableScore x) (hy : S.StableScore y) :
    crop S s (interp x y t) = interp (crop S s x) (crop S s y) t := by
  obtain ⟨f, rfl, -⟩ := two_parts s
  let M := S.map f
  have h : M.StableScore x := hx.map _
  have g : M.StableScore y := hy.map _
  change M.loc true _ = interp (M.loc true x) (M.loc true y) _
  rw [Score2.interp_eq _ _ ht ht', Score2.interp_eq _ _ ht ht',
    (h.scale _).loc_add (g.scale _), h.loc_scale, g.loc_scale]

theorem dist_sq_blocks [Fintype I] (hx : S.StableScore x) (hy : S.StableScore y) :
    dist x y^2 = ∑ i, dist (S.loc i x) (S.loc i y)^2 :=
  calc
    _ = dist (S.mixScore fun _ => x) (S.mixScore fun _ => y)^2 := by
      rw [hx.mix_const, hy.mix_const]
    _ = _ := S.dist_sq_mixScore ..

theorem dist_sq_two (s : Set I) (hx : S.StableScore x) (hy : S.StableScore y) :
    dist x y^2 = dist (crop S s x) (crop S s y)^2 + dist (crop S sᶜ x) (crop S sᶜ y)^2 := by
  obtain ⟨f, rfl, h⟩ := two_parts s
  rw [h, dist_sq_blocks (hx.map f) (hy.map f), Fintype.sum_bool]
  rfl

theorem crop_disjoint (hx : S.StableScore x) (hy : S.StableScore y)
    {J : Type} [Fintype J] {s : J → Set I} (h : Pairwise (Function.onFun Disjoint s)) :
    ∑ j, dist (crop S (s j) x) (crop S (s j) y)^2 ≤ dist x y^2 := by
  classical
  let f : I → Option J := fun i =>
    if a : ∃ j, i ∈ s j then some a.choose else none
  have hf (j) : s j = f ⁻¹' {some j} := by
    ext i
    change i ∈ s j ↔ f i = some j
    dsimp [f]
    split
    next a =>
      constructor
      · intro g
        by_contra e
        exact Set.disjoint_left.mp (h (mt (congrArg some) e)) a.choose_spec g
      · rintro ⟨⟩
        exact a.choose_spec
    next a => simp_all
  rw [dist_sq_blocks (hx.map f) (hy.map f), Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  apply Finset.sum_le_sum
  intros
  rw [hf]
  exact le_rfl

theorem crop_eq [Finite I] {s : Set I} (hx : S.StableScore x) (hy : S.StableScore y)
    (e : ∀ i ∈ s, S.loc i x = S.loc i y) :
    crop S s x = crop S s y := by
  ext t : 2
  rw [crop, crop, Sb.ge_subScore, Sb.ge_subScore, Sb.pull_incl_eq_iff]
  refine ((hx t).inf (S.stable_part s)).eq_of_block ((hy t).inf (S.stable_part s)) fun i => ?_
  rw [inf_assoc, inf_assoc]
  by_cases h : i ∈ s
  · rw [inf_eq_right.mpr (S.block_le_part h), ← Sb.pull_incl_eq_iff,
      ← Split.ge_loc, ← Split.ge_loc, e i h]
  · rw [Split.block, ← Split.part_inter, Set.inter_singleton_of_notMem h, Split.part_empty,
      inf_bot_eq, inf_bot_eq]



/-!
## Erasure

The shifted energy on a set of blocks has an upper bound after transporting from
a second split. The key hypothesis compares **only the packs of the set on one
side, complement on the other**: small overlap. We get the bound from comparing
univariate cuts at each level in range. Perturbations cost controlled errors.

With the reverse small-overlap hypothesis too, the two shifted energies agree up to error.
By polarization the same is true of distances between two flags that split both ways.
-/

variable {J : Type} {E : Layout X I} {F : Layout X J} {s : Set I} {t : Set J} {δ : ℝ}

def part (E : Layout X I) (s : Set I) : Sb X := E.pack.push (E.split.part s)

theorem tail_compare (ed : E.defect (len C) ≤ δ^2)
    (h : rk (part E s ⊓ part F tᶜ) ≤ δ^2) {A} (ha : F.split.Stable A) :
    rk (E.pack.flip.push (F.pack.push A) ⊓ E.split.part s) ≤
      rk (A ⊓ F.split.part t) + 3*δ^2 := by
  let U := E.pack.flip.push (F.pack.push A) ⊓ E.split.part s
  let P := E.pack.push U
  have h₁ : rk U ≤ rk P + δ^2 := by
    rw [← sub_le_iff_le_add', Sb.rk_eq, Sb.rk_eq]
    exact (abs_sub_le_iff.mp (E.pack.push_change (len C) U)).2.trans ed
  have h₂ : gap P (F.pack.push A) ≤ δ^2 := by
    refine (gap_mono_left (E.pack.push_mono inf_le_left) _).trans ?_
    refine (gap_le_rdist ..).trans (le_trans ?_ ed)
    have q := E.pack.flip.dist_push_push (F.pack.push A)
    rw [RelA.flip_flip, dist_eq_rdist, RelA.defect_flip] at q
    exact q
  have h₃ : gap (F.pack.push A) (part F tᶜ) ≤ rk (A ⊓ F.split.part t) := by
    refine (F.pack.gap_push ..).trans ((gap_anti_right (show A ⊓ _ ≤ _ from inf_le_right) _).trans ?_)
    have g := ha.part_add_compl t
    have z : gap (A ⊓ F.split.part t) (A ⊓ F.split.part tᶜ) ≤ rk (A ⊓ F.split.part t) :=
      sub_le_self _ (rk_nonneg _)
    rw [gap_eq, g] at z
    rw [gap, inf_eq_right.mpr inf_le_left]
    exact z
  have h₄ : rk (P ⊓ part F tᶜ) ≤ δ^2 :=
    (rk_mono (inf_le_inf (E.pack.push_mono inf_le_right) le_rfl)).trans h
  have w := (gap_triangle ..).trans (add_le_add h₂ h₃)
  rw [gap] at w
  change rk U ≤ _
  linear_combination h₁ + h₄ + w


def bottomEnergy (b : ℝ) (x : Flag X) : ℝ :=
  dist x (.constant (-b)) ^ 2

theorem polarized (b : ℝ) (x y : Flag X) :
    dist x y^2 =
      2*(bottomEnergy b x + bottomEnergy b y) - 4*bottomEnergy b (interp x y (1/2)) := by
  have t0 : (0:ℝ) ≤ 1/2 := by norm_num
  have t1 : (1/2:ℝ) ≤ 1 := by norm_num
  have n (u : Flag X) :
      pairing u (.constant b) = -pairing u (.constant (-b)) := by
    simp [Score2.pairing_eq]
  have g := pairing_interp_ge x y (.constant b) t0 t1
  simp only [n] at g
  have eq : (1 - 1/2)*pairing x (.constant (-b)) + 1/2*pairing y (.constant (-b)) =
      pairing (interp x y (1/2)) (.constant (-b)) := by
    exact le_antisymm (pairing_interp_ge x y _ t0 t1) (by linear_combination g)
  unfold pairing at eq
  rw [flatTriangle_zero x y _ t0 t1] at eq
  unfold bottomEnergy
  linear_combination 8 * eq

structure Ready (b δ : ℝ) (E : Layout X I) : Prop where
  fine : Fine b δ E.pack
  size : len C E.obj ≤ 16

variable {u u' : Flag E.obj} {v v' : Flag F.obj} {e : ℝ}

def eraseFee (b δ e : ℝ) := 24*b^2*δ^2 + 32*b*(e+e+4*b*δ)

theorem erase_energy (ed : Ready b δ E) (overlap : rk (part E s ⊓ part F tᶜ) ≤ δ^2)
    (eu : Matches b E x u e) (fv : Matches b F x v e) :
    bottomEnergy b (crop E.split s u) ≤
      bottomEnergy b (crop F.split t v) + eraseFee b δ e := by
  let w := send b E.pack.flip (send b F.pack v)
  have hb := ed.fine.1
  have bw : Band b w := send_band hb _ _
  have c {Z : C} : Band b (.constant (-b) : Flag Z) :=
    .constant le_rfl (by linarith)
  have q : bottomEnergy b (crop E.split s w) ≤
      bottomEnergy b (crop F.split t v) + 24*b^2*δ^2 := by
    rw [bottomEnergy, bottomEnergy, show 24*b^2*δ^2=8*b^2*(3*δ^2) by ring]
    nth_rw 2 [← one_mul (dist _ _ ^ 2)]
    refine Score.d2_sq_le_of_gap_add zero_le_one hb (by positivity)
      (crop F.split t v).l2 (Score2.constant (-b)).l2 (crop_band _ _ bw) c ?_ ?_
    · intro p q hp hq hpq
      simp only [Score2.toScore_constant, Score.ge_constant, ite_eq_right hp.not_ge,
        one_mul, gap, inf_bot_eq, rk_bot, sub_zero, crop_rank]
      dsimp only [w, send]
      rw [RelA.ge_pushScore_of_mem _ _ (hp.trans_le hpq) hq,
        RelA.ge_pushScore_of_mem _ _ (hp.trans_le hpq) hq]
      exact tail_compare ed.fine.3 overlap (fv.2 _)
    · intro p q hp hq hpq
      simp only [Score2.toScore_constant, Score.ge_constant, ite_eq_right (hp.trans_le hpq).not_ge,
        one_mul, gap, bot_inf_eq, sub_self, zero_add]
      positivity
  have d : dist (crop E.split s u) (crop E.split s w) ≤ e+e+4*b*δ := by
    rw [dist_comm]
    exact (crop_dist ..).trans ((dist_triangle ..).trans
      (add_le_add ((send_dist ..).trans ((dist_triangle ..).trans
        (add_le_add fv.3 ((dist_comm ..).le.trans eu.3)))) (ed.fine.back eu.1)))
  have dd : bottomEnergy b (crop E.split s u) - bottomEnergy b (crop E.split s w) ≤
      32*b*(e+e+4*b*δ) := by
    have diam {z} (hz : Band b z) : dist (crop E.split s z) (.constant (-b)) ≤ 16*b := by
      rw [← crop_constant E.split s]
      exact (crop_dist ..).trans (hz.diam c hb ed.size)
    rw [bottomEnergy, bottomEnergy, sq_sub_sq]
    refine (mul_le_mul_of_nonneg_left ((abs_sub_le_iff.mp (abs_dist_sub_le ..)).1.trans d)
      (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (dist_nonneg.trans d)
    linear_combination diam eu.1 + diam bw
  rw [eraseFee]
  linear_combination dd + q

def sideFee (b δ e : ℝ) :=
  4*eraseFee b δ e + 4*eraseFee b δ (4*b*δ+e)

variable [Finite I] [Finite J]

theorem erase_dist (ed : Ready b δ E) (fd : Ready b δ F)
    (he : rk (part E s ⊓ part F tᶜ) ≤ δ^2)
    (hf : rk (part F t ⊓ part E sᶜ) ≤ δ^2)
    (eu : Matches b E x u e) (fv : Matches b F x v e)
    (eu' : Matches b E y u' e) (fv' : Matches b F y v' e) :
    dist (crop E.split s u) (crop E.split s u')^2 ≤
      dist (crop F.split t v) (crop F.split t v')^2 + sideFee b δ e := by
  have lo := erase_energy ed he eu fv
  have hi := erase_energy ed he eu' fv'
  have t0 : (0:ℝ) ≤ 1/2 := by norm_num
  have t1 : (1/2:ℝ) ≤ 1 := by norm_num
  have mi := erase_energy fd hf (fv.inter fd.fine fv' t0 t1) (eu.inter ed.fine eu' t0 t1)
  rw [crop_inter _ t0 t1 fv.2 fv'.2, crop_inter _ t0 t1 eu.2 eu'.2,
    show (1 - 1/2)*e + 1/2*e = e by ring] at mi
  rw [polarized b, polarized b, sideFee]
  linear_combination 2 * lo + 2 * hi + 4 * mi

/-- Capacity g: at least 1/g disjoint replicas on the neighbor. -/
def Capacity (E : Layout X I) (s : Set I) (F : Layout X J) (δ g : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin n → Set J), 1 ≤ g*n ∧ Pairwise (Function.onFun Disjoint t) ∧
    ∀ j, rk (part E s ⊓ part F (t j)ᶜ) ≤ δ^2 ∧ rk (part F (t j) ⊓ part E sᶜ) ≤ δ^2

def home (b δ e g D : ℝ) :=
  √(g*(D+(e+e)+8*b*δ)^2 + sideFee b δ e)

/-- Average; pay g times global squared distance plus further errors. -/
theorem erase (ed : Ready b δ E) (fd : Ready b δ F)
    {g : ℝ} (cap : Capacity E s F δ g)
    (eu : Matches b E x u e) (fv : Matches b F x v e)
    (eu' : Matches b E y u' e) (fv' : Matches b F y v' e)
    {D} (hd : dist x y ≤ D) :
    dist (crop E.split s u) (crop E.split s u') ≤ home b δ e g D := by
  obtain ⟨n, t, hn, hc, ho⟩ := cap
  have nn : (n:ℝ) ≠ 0 := by intro z; rw [z, mul_zero] at hn; norm_num at hn
  have bnd : (n:ℝ)*(dist (crop E.split s u) (crop E.split s u')^2 - sideFee b δ e) ≤ dist v v'^2 :=
    calc
      _ = ∑ _ : Fin n, _ := (by simp : ∀ c : ℝ, (n:ℝ)*c = ∑ _ : Fin n, c) _
      _ ≤ _ := by
        refine le_trans ?_ (crop_disjoint fv.2 fv'.2 hc)
        exact Finset.sum_le_sum fun j _ =>
          sub_le_iff_le_add.mpr (erase_dist ed fd (ho j).1 (ho j).2 eu fv eu' fv')
  apply Real.le_sqrt_of_sq_le
  rw [← sub_le_iff_le_add]
  refine le_of_mul_le_mul_left ?_ ((Nat.cast_nonneg n).lt_of_ne (Ne.symm nn))
  refine bnd.trans ?_
  rw [← mul_assoc, mul_comm (n:ℝ) g]
  exact (pow_le_pow_left₀ dist_nonneg
    ((fv.dist_le fd.fine fv').trans (add_le_add (add_le_add hd le_rfl) le_rfl)) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hn)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner
