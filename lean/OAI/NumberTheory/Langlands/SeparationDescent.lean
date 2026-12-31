module

public import OAI.NumberTheory.Langlands.Separation.Wind
public import OAI.NumberTheory.Langlands.Separation.Meso
public import OAI.NumberTheory.Langlands.SeparatingFlags
import OAI.NumberTheory.Langlands.Separation.Entry
import OAI.NumberTheory.Langlands.Separation.Smoothing
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Uniform descent to specified block sizes

For slot count m, sufficiently many bits per slot, produce flags
with controlled switch costs, definite expected width against the
sum of slot Gaussians, and approximate invariance under requested
matrices. Uniform across a class.

Either immediate from mesoscopic flags and switch-width estimate,
or from separation by taking arbitrarily many blocks, smoothing,
and retaining one block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArrayLens

variable {R : Type*} [DecidableEq R]

@[simps]
def slot (X : Type*) (i : R) : ArrayLens X (R → X) where
  get x := x i
  put x y := Function.update x i y
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

theorem slot_apart (X : Type*) {i j : R} (h : i ≠ j) : (slot X i).Apart (slot X j) :=
  fun _ _ _ => Function.update_comm h ..

end ArrayLens

namespace Separation

open Score ArrayLens Filter

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {m L : ℕ} {E : C}

theorem slotSwitch_eq (F : WordScore L m E) (i : Fin m) :
    slotSwitch F i = ((slot _ i).focus F).switch := by
  rw [slotSwitch, switch_emb _ (whole _), moved2, MatIso.ofEquiv_act, tile_eq]
  rfl

def breeze (L m : ℕ) := wind (id : Words L m → _)

structure Light (κ H ε : ℝ) (s : Finset (Gate L m)) (F : WordScore L m E) : Prop where
  positive : 0 < len C E
  bounded : F.Bounded
  cost : ∑ i, slotSwitch F i ^ 2 ≤ H
  width : Real.sqrt m * κ ≤ F.gwidth (breeze L m)
  motion : ∀ g ∈ s, F.moved2 g ≤ ε

def LightAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (κ H : ℝ) (m t L : ℕ) (ε : ℝ) : Prop :=
  ∀ s : Finset (Gate L m), s.card ≤ t →
    ∃ E : C, ∃ F : WordScore L m E, Light κ H ε s F

def UniformLight (P : ClassPred) : Prop :=
  ∃ κ > 0, ∃ H > 0, ∀ m > 0, ∀ t, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → LightAt C κ H m t L ε

theorem UniformMeso.light {P : ClassPred} (h : UniformMeso P) :
    UniformLight P := by
  classical
  obtain ⟨s, hs, H, c, h⟩ := h
  obtain ⟨δ, hd, κ, hk, ht⟩ := wind_tolerances hs H
  refine ⟨κ, hk, max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro m hm t ε he
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  filter_upwards [h m hm (t+2) (min δ ε) (lt_min hd he), eventually_ge_atTop 8]
    with L h hL C _ _ _ _ hC u hu
  let f := Equiv.refl (Words L m)
  obtain ⟨E, F, hp, hf⟩ := h C hC (u ∪ windTests f hL)
    ((Finset.card_union_le ..).trans (Nat.add_le_add hu (card_windTests ..)))
  refine ⟨E, F, hp, hf.range.bounded, hf.slots.trans (le_max_right ..), ?_, ?_⟩
  · have i := wind_switch f hL hf.range.l2 (fun g hg =>
      (hf.motion _ (Finset.mem_union_right _ hg)).trans (min_le_left ..))
    rw [Fintype.card_fin] at i
    exact le_trans (mul_le_mul_of_nonneg_left
      (ht _ (switch1_nonneg _) ((pow_le_pow_left₀ hs.le hf.switch 2).trans hf.range.switch_sq))
      (Real.sqrt_nonneg _)) i
  · exact fun g hg => (hf.motion _ (Finset.mem_union_left _ hg)).trans (min_le_right ..)

variable [NeZero m]

private def slotTests (L m : ℕ) : Finset (Gate L m) := by
  classical
  exact Finset.univ.biUnion fun i =>
    (Walsh.tests (by simp [Nat.card_eq_fintype_card] :
      Nat.card (Bits L) = 2^L)).image (slot _ i).mat

omit [NeZero m] in
private theorem card_slots (hL : m+1 ≤ L) :
    (slotTests L m).card ≤ 2 ^ (2*L) := by
  classical
  unfold slotTests
  refine (Finset.card_biUnion_le_card_mul _ _ (2^L+1)
    (fun _ _ => Finset.card_image_le.trans (Walsh.card_tests _))).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ 2^m * (2^L+1) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ ≤ 2^m * 2^(L+1) := Nat.mul_le_mul_left _ (by
      rw [pow_succ]; have : 0 < 2^L := by positivity
      omega)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem slot_cost {F : WordScore L m E} (hf : F.L2) {H : ℝ}
    (h : ∀ g ∈ slotTests L m, F.moved2 g ^ 2 * m ≤ H) :
    ∑ i, slotSwitch F i ^ 2 ≤ 121 * H := by
  classical
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  apply le_of_mul_le_mul_right _ hm
  rw [Finset.sum_mul]
  have hc : Nat.card (Bits L) = 2^L := by simp [Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ _ : Fin m, 121 * H := Finset.sum_le_sum (fun i _ => by
      obtain ⟨g, hg, hi⟩ := Walsh.switch_test hc (hf.focus (slot _ i))
      rw [moved2_focus, ← slotSwitch_eq] at hi
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (show 0 ≤ slotSwitch F i from nd2_nonneg ..) hi 2) hm.le).trans ?_
      have j := h _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)
      linarith)
    _ = _ := by simp; ring

private abbrev Blocks (L m r : ℕ) := Fin r → Words L m

private def unroll (L m r : ℕ) :
    Blocks L m r ≃ (Fin r × Fin m → Bits L) := (Equiv.curry ..).symm

variable {r : ℕ} [NeZero r] {F : Score (Sb (copies (Fin r → Words L m) E))}

open GaussianRows

omit [QLinear C] [NeZero m] [NeZero r] in
private theorem block_sum (hf : F.L2) :
    F.gwidth (wind (unroll L m r)) ≤
      ∑ i : Fin r, ((slot _ i).focus F).gwidth (breeze L m) := by
  simp_rw [gwidth_focus]
  apply gwidth_le_sum hf
  intro x y
  rw [inc_wind, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ =>
    (inc_wind (id : Words L m → _) (x i) (y i)).symm.le

omit [QLinear C] [NeZero m] in
private theorem block_pick {κ : ℝ} (hf : F.L2)
    (h : Real.sqrt (r*m) * κ ≤ F.gwidth (wind (unroll L m r))) :
    ∃ i : Fin r, Real.sqrt m * κ ≤
      (((slot _ i).focus F).scale (Real.sqrt r)).gwidth (breeze L m) := by
  simp_rw [scale_gwidth _ _ (Real.sqrt_nonneg _)]
  by_contra! bad
  have j := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bad i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at j
  apply j.not_ge
  apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left (h.trans (block_sum hf)) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (by positivity), mul_assoc (Real.sqrt (_:ℝ)), ← mul_assoc (Real.sqrt (r:ℝ)),
    Real.mul_self_sqrt (by positivity)]

private theorem extract {κ ε H : ℝ} (hp : 0 < len C E) (hf : F.Bounded)
    (h : Real.sqrt (r*m) * κ ≤ F.gwidth (wind (unroll L m r))) (he : 0 ≤ ε)
    (s : Finset (Gate L m))
    (h₁ : ∀ i : Fin r, ∀ g ∈ s, F.moved2 ((slot _ i).mat g)^2 * r ≤ ε^2)
    (h₂ : ∀ i : Fin r, ∀ g ∈ slotTests L m,
      F.moved2 ((slot _ i).mat g)^2 * r * m ≤ H) :
    ∃ E' : C, ∃ G : WordScore L m E', Light κ (121 * H) ε s G := by
  obtain ⟨i, hi⟩ := block_pick hf.l2 h
  have hb := (hf.focus (slot _ i)).scale (Real.sqrt r)
  refine ⟨_, _, (slot _ i).focus_pos hp, hb, slot_cost hb.l2 ?_, hi, ?_⟩
  · intro g hg
    rw [moved2_scale _ _ (Real.sqrt_nonneg _), moved2_focus, mul_pow,
      Real.sq_sqrt (by positivity), mul_comm (r:ℝ)]
    exact h₂ i g hg
  intro g hg
  apply le_of_sq_le_sq _ he
  rw [moved2_scale _ _ (Real.sqrt_nonneg _), moved2_focus, mul_pow,
    Real.sq_sqrt (by positivity), mul_comm (r:ℝ)]
  exact h₁ i g hg

private theorem descend_one {t N : ℕ} {s δ κ ε a : ℝ}
    (h : WeakAt C s δ a (L*(r*m)))
    (ht : ∀ z ≥ 0, (s/2)^2 ≤ (1 - -1)*z → κ ≤ windK*z - (1+8*windK)*(6*δ))
    (hs : δ ≤ s/8) (hd : 0 < δ)
    (hN : 0 < N) (ha : 24 ≤ a*N)
    (he : 0 < ε) (hl : max 8 (max N (m+1)) ≤ L)
    (hw : 16 * N * ((t:ℝ)+1) ≤ ε^2 * L) :
    LightAt C κ (121 * (48*N)) m t L ε := by
  classical
  have hm : 0 < m := NeZero.pos m
  have hr : 0 < r := NeZero.pos r
  have hL : 8 ≤ L := by omega
  have hcost : Fintype.card (Fin r) * N ≤ L*(r*m) := by
    rw [Fintype.card_fin, ← mul_assoc, Nat.mul_comm r N]
    exact (Nat.mul_le_mul_right r (by omega : N ≤ L)).trans (Nat.le_mul_of_pos_right _ hm)
  have hlN : N ≤ L*(r*m) := by
    exact le_trans (by omega : N ≤ L) (Nat.le_mul_of_pos_right _ (by positivity))
  intro u hu
  let f := unroll L m r
  let tgs : Bool → Finset (Gate L m) := fun b => cond b u (slotTests L m)
  let A := fun (i : Fin r) b => (tgs b).image (slot _ i).mat
  let d := fun b => cond b t (2*L)
  have hA i b : (A i b).card ≤ 2^d b := by
    refine Finset.card_image_le.trans ?_
    cases b
    · exact card_slots (by omega : m+1 ≤ L)
    · exact hu.trans Nat.lt_two_pow_self.le
  have hc i j (hne : i ≠ j) a b :
      ∀ x ∈ A i a, ∀ y ∈ A j b, Commute x y := by
    simp only [A, Finset.mem_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    exact (slot_apart _ hne).commute _ _
  have nw (b : ℕ) : (windTests f hL).card ≤ 2^(4*(b+1)) :=
    (card_windTests ..).trans
      ((pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨E, F, hF, h1, h2⟩ := h.smooth_seed hd hN hlN ha
    (by simpa using card_code f) hcost (nw _) A d hA hc
  refine extract hF.pos hF.range.bounded ?_ he.le u ?_ ?_
  · have i := wind_switch f hL hF.range.l2 h1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at i
    refine le_trans (mul_le_mul_of_nonneg_left
      (ht _ (switch1_nonneg F) ?_) (Real.sqrt_nonneg _)) i
    refine (pow_le_pow_left₀ (show 0 ≤ s/2 by linarith only [hs, hd]) ?_ 2).trans
      hF.range.switch_sq
    linarith only [hs, hF.switch]
  · intro i g hg
    have j := h2 i true _ (Finset.mem_image_of_mem (slot _ i).mat hg)
    simp only [d, Bool.cond_true, Nat.cast_mul] at j
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)*m)
    have hm' : (ε^2 * L : ℝ) ≤ ε^2 * L * m := by
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
    linarith only [hm', j, hw]
  · intro i g hg
    have j := h2 i false _ (Finset.mem_image_of_mem (slot _ i).mat hg)
    simp only [d, Bool.cond_false, Nat.cast_mul, Nat.cast_ofNat] at j
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ))
    have : (N:ℝ) ≤ N * (L:ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ L))
    linarith only [this, j]

theorem descent : UniformLight (fun C => Separating C) := by
  let s : ℝ := 1/200
  have hs : 0 < s := by unfold s; norm_num
  obtain ⟨d, hd, κ, hk, ht⟩ := wind_tolerances (half_pos hs) 1
  let δ := min (s/8) (d/6)
  have hδ : 0 < δ := by unfold δ; positivity
  have h6 : 6 * δ ≤ d := by linarith [show δ ≤ d/6 from min_le_right ..]
  obtain ⟨N, hN⟩ := exists_nat_gt (24/(δ^2/2))
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by exact lt_trans (by positivity) hN)
  refine ⟨κ, hk, 121 * (48*N), by positivity, fun m hm t ε he => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  filter_upwards [eventually_ge_atTop (max 8 (max N (m+1))),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (16*N*((t:ℝ)+1)/ε^2))] with L hL hw C _ _ _ _ hC
  obtain ⟨b, hb⟩ := eventually_atTop.mp (entry_sep hC δ hδ)
  have i : b ≤ L*((b+1)*m) :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ hm).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  refine descend_one (s := s) (hb _ i) ?_ (min_le_left ..) hδ hn
    ((div_lt_iff₀' (by positivity)).mp hN).le he hL
    ((div_le_iff₀' (by positivity)).mp hw)
  intro z hz hz'
  have := windK_pos
  apply le_trans (ht z hz hz')
  gcongr

end OAI.NumberTheory.Langlands.Separation
