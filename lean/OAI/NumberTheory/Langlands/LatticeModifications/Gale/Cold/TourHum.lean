module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Cold.TourTurn

/-!
# Analytic pulse

Scale the cold-ear analytic gauge by a fixed bracket strictly clearing
its pole budget (or 1 in the zero budget case). For the active block's
columns, there are then actual columns inside the current larger deck:
we compute using representatives for the modification, not analytically
varying. Quotient coordinates are the high pitch block times the scale.
Meanwhile, embedded via fixed ambient frame and strip, these columns are
analytic via the meromorphic gauge itself.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {n : ℕ} {E L ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Shelf ι n E L} {X : Sheet p}

namespace Cold

open ArithmeticGeometry.Langlands
open Real Digit _root_.OAI.NumberTheory.Langlands.LatticeModifications.Step

local notation "A" => AinfC p
local notation "R" => FrameC p

lemma bracket {q : ℚ} (hq : 0 ≤ q) : ‖WB.of (boxBracket p q)‖ =
    exp (-(q * logP p)) := by
  rw [boxBracket_eq]

  rw [WB.of_teichmuller, WB.norm_teich, boxTilt_val _ hq, Tilt.norm_scale]
  have hp : 0 < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [pRad, rpow_def_of_pos hp, logP, mul_neg, mul_comm (q : ℝ)]

variable (q : ℚ) (x : Post p n E) {b : ℝ}

def WBcol (e : E) (j i : Fin n) :=
  WB.of (boxBracket p q) * Gauge.matrix (edge x).src e i j

def col (e : E) (j i : Fin n) : A :=
  Classical.epsilon fun a => WB.of a = WBcol q x e j i

structure Clear : Prop where
  col_ok (e j i) : WB.of (col q x e j i) = WBcol q x e j i
  change_ok : Changes (edge x) (Gauge.map MF.of (slab x)) x.mer
  pos : 0 ≤ q

lemma clear (h : x.Good b) (hq : 0 ≤ q) (hb : b ≤ q * logP p) : Clear q x := by
  refine ⟨fun e j i => ?_, changes h, hq⟩
  apply Classical.epsilon_spec (p := fun a => WB.of a = WBcol q x e j i)
  apply (WB.norm_le_one_iff _).mp
  apply (norm_mul_le ..).trans
  rw [bracket hq]
  refine (mul_le_mul_of_nonneg_left ((clean h).pole.1 e i j) (exp_pos _).le).trans ?_
  rwa [← exp_add, exp_le_one_iff, neg_add_nonpos_iff]

local notation "inc" => algebraMap (AinfC p) (FrameC p)

def stripCol (e : E) (j : Fin n) : Fin n → R :=
  (slab x e).val *ᵥ fun i => inc (col q x e j i)

variable {q x}

lemma stripCol_spec (h : Clear q x) (e j i) :
    MF.of (stripCol q x e j i) =
    MF.ofWB (WB.of (boxBracket p q)) * (x.mer e).val i j := by
  rw [← h.change_ok.eqn]
  change MF.of (∑k, (slab x e).val i k * inc (col q x e j k)) =
    _ * ((Gauge.map MF.of (slab x) e).val *
      (Gauge.map MF.ofWB (edge x).src e).val) i j
  rw [map_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, MF.of_algebraMap, h.col_ok, WBcol, map_mul]
  exact mul_left_comm _ _ _

lemma stripCol_lit {x : X.Pt → Post p n E} (h : ∀ z, Clear q (x z))
    (ha : Post.Lit X x) (e j i) :
    (fun z => stripCol q (x z) e j i) ∈ X.lit := by
  rw [X.mem_lit]
  simp only [stripCol_spec (h _), ← Pi.mul_def]
  apply X.series.mul_mem (X.series_const _)
  obtain ⟨m, hm⟩ := ha.mer
  exact (X.mem_series _).mpr ⟨(m e).val i j, fun z =>
    congrArg (fun f => (f e).val i j) (hm z)⟩

variable (q x)
variable (s : Shelf ι n E L) (l : L) (v : Places p n E L) (f : Fr p ι) (e : E)

open Function

def pre (j : Fin n) : ι → A :=
  extend (s.strip l e) (col q x e j) (fun _ => 0)

def row (j : Fin n) : ι → R :=
  extend (s.strip l e) (stripCol q x e j) (fun _ => 0)

lemma fill (j) :
    (s.fill (basis l x.step x.tag x.src x.dst v)).val *ᵥ (inc ∘ pre q x s l e j) =
      row q x s l e j := by
  classical
  funext i
  unfold pre row
  rw [mulVec, dotProduct]
  let m := (s.fill (basis l x.step x.tag x.src x.dst v)).val
  calc
    _ = ∑k, m i (s.strip l e k) * inc (col q x e j k) := by
      symm
      apply Fintype.sum_of_injective _ (s.strip l e).injective
      · intro k hk
        rw [Function.comp_apply, extend_apply' _ _ _ hk, map_zero, mul_zero]
      · intro k
        rw [Function.comp_apply, (s.strip l e).injective.extend_apply]
    _ = _ := by
      by_cases h : i ∈ Set.range (s.strip l e)
      · obtain ⟨a, rfl⟩ := h
        rw [(s.strip l e).injective.extend_apply]
        simp only [m, s.fill_diag, basis, update_self]
        rfl
      · rw [extend_apply' _ _ _ h]
        simp [m, s.fill_other' _ h]

def pulse : ι → ι → R :=
  extend (s.strip l e) (fun j => f.val *ᵥ row q x s l e j) (fun _ => 0)

variable {q x}
lemma pulse_ray {x : X.Pt → Post p n E} (h : ∀ z, Clear q (x z))
    (ha : Post.Lit X x) (i) :
    X.Ray fun z => pulse q (x z) s l f e i := by
  unfold pulse
  by_cases hi : i ∈ Set.range (s.strip l e)
  · obtain ⟨j, rfl⟩ := hi
    intro k
    simp only [(s.strip l e).injective.extend_apply, mulVec, dotProduct,
      ← Finset.sum_fn, ← Pi.mul_def]
    apply sum_mem
    intro a _
    apply X.lit.mul_mem (X.lit_const _)
    unfold row
    by_cases hc : a ∈ Set.range (s.strip l e)
    · obtain ⟨b, rfl⟩ := hc
      simp only [(s.strip l e).injective.extend_apply]
      exact stripCol_lit h ha _ _ _
    · simp only [extend_apply' _ _ _ hc]
      exact X.lit_const _
  · simp only [extend_apply' _ _ _ hi]
    exact Sheet.ray_const _

lemma pulse_apply (q : ℚ) (x : Post p n E) (j) :
    ((ear s l v f x).lens.frame⁻¹).val *ᵥ
      pulse q x s l f e (s.strip l e j) = inc ∘ pre q x s l e j := by
  rw [pulse, (s.strip l e).injective.extend_apply,
    ← fill _ _ _ _ v, mulVec_mulVec, ← Units.val_mul, mulVec_mulVec]
  simp only [ear, lens]
  rw [← Units.val_mul, mul_assoc, inv_mul_cancel, Units.val_one, one_mulVec]

open Edge

omit [Fintype ι] in
lemma kernel_entry (d : Step n E) (t : StringTag p) (g : d.Edge t.mer) (i j) :
    (kernel s l d t g).val (index s l d i) (index s l d j) =
      t.theta (Gauge.matrix g.src d.factor i j) := by
  let a := index s l d
  change notes d t _ _ g (a.symm (a i)) (a.symm (a j)) = _
  rw [a.symm_apply_apply, a.symm_apply_apply, notes_apply]

lemma reads (h : Clear q x) :
    (ear s l v f x).Reads (q * logP p) (pulse q x s l f x.step.factor) := by
  let g := ear s l v f x
  let a : Face x.step ≃ g.lens.pick := index s l x.step
  refine ⟨g.lens.θ (boxBracket p q), g.lens.bracket h.pos, fun j => ?_⟩
  obtain ⟨j, rfl⟩ := a.surjective j
  let e := x.step.factor
  refine ⟨pre q x s l e j, pulse_apply s l v f _ _ _ _, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := a.surjective i
  change (Untilt.eval x.tag.primitive (pre q x s l e j (s.strip l e i))).val =
    (Untilt.eval x.tag.primitive (boxBracket p q)).val *
    (kernel s l _ _ (edge x)).val (index s l x.step i) (index s l x.step j)
  rw [pre, (s.strip ..).injective.extend_apply, kernel_entry,
      ← Tag.theta_of, ← Tag.theta_of, h.col_ok, WBcol, map_mul]

lemma clearance (p : Nat.Primes) (hb : 0 ≤ b) :
    ∃ q : ℚ, 0 ≤ q ∧ q * logP p ∈ Set.Icc b (2 * b) := by
  have hp := logP_pos p
  obtain rfl | hb := hb.eq_or_lt
  · exact ⟨0, by simp⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hp).mpr (show b < 2 * b by linarith))
  have : (0 : ℝ) ≤ q := le_of_lt (lt_trans (div_pos hb hp) h₁)
  exact ⟨q, by exact_mod_cast this, (div_le_iff₀ hp).mp h₁.le, (le_div_iff₀ hp).mp h₂.le⟩

lemma hum {x : X.Pt → Hop p n E L} (hb : 0 ≤ b)
    (v : X.Pt → Places p n E L) (f : X.Pt → Fr p ι)
    (h : Hop.Lit X x) (hx : ∀ z, (x z).post.Good b) (hf : ∀ z w, f z = f w) :
    Hums X b (fun z => ear s (x z).lane (v z) (f z) (x z).post) where
  pick z w := by
    change Cold.pick s (x z).lane (x z).post.step =
      Cold.pick s (x w).lane (x w).post.step
    rw [h.lane z w, h.post.step z w]
  reads := by
    obtain ⟨q, hq, Q⟩ := clearance p hb
    have C z := clear _ _ (hx z) hq Q.1
    refine ⟨_, ⟨hb.trans Q.1, Q.2⟩,
      fun i z => pulse q _ s _ _ _ i, fun i => ?_, fun z => reads s _ _ _ (C z)⟩
    rcases isEmpty_or_nonempty X.Pt with a | ⟨⟨w⟩⟩
    · intro k
      convert X.lit_const 0 using 1
    · have g z : pulse q (x z).post s (x z).lane (f z) (x z).post.step.factor i =
          pulse q (x z).post s (x w).lane (f w) (x w).post.step.factor i := by
        rw [hf z w, h.lane z w, h.post.step z w]
      beta_reduce
      rw [funext g]
      exact pulse_ray _ _ _ _ C h.post i

end Cold

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
