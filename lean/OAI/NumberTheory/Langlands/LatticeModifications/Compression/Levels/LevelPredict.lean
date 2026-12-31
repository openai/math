module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
import OAI.NumberTheory.Langlands.FinLaw.Integer
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi

/-!
# Prediction under a change of box

Work coordinate-by-coordinate, bounding the entropy of an integer
offset using its first absolute moment. `predict_one` abstracts away how
the variables are made; `predict` is the case we'll need.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels
open FinLaw

variable {ε R : ℝ}

section Axis

variable {Ω Y : Type} [Finite Ω] [Nonempty Ω]
  {b b' : Cell} (x : Ω → ℝ) (d err : Ω → ℝ)

/-- Predicting the fine bin when we know y, which already predicts the
coarse bin. The positions are x+d and x+d+err, up to integer
offsets known given y (captured in the congruence hypotheses). -/
private lemma predict_one (he : 0 ≤ ε) (hR : 2 ≤ R)
    (hw : b.w = b'.w ∨ 1 ≤ 16 * ε * b.w)
    (hx : ∀ a, x a ∈ Set.Ico 0 b.w) (hd : ∀ a, |d a| ≤ R)
    (he₁ : ∀ a, |err a| ≤ 64 * ε)
    (he₂ : 16 * ε < b.pitch → ∀ a, err a = 0)
    (even : ∀ u ∈ ticks b.pitch, ∃ g : Ω ≃ Ω,
      ∀ a, Cong (ticks b.w) (x (g a)) (x a + u) ∧ d (g a) = d a)

    (y : Ω → Y) (p : Ω → b'.Bin)
    (hy : ∀ a a', y a = y a' →
      Cong (ticks b.w) (⌊x a + d a⌋:ℝ) (⌊x a' + d a'⌋:ℝ))
    (hp : ∀ a a', y a = y a' →
      Cong (ticks b'.w) (⌊x a + d a + err a⌋:ℝ) (⌊x a' + d a' + err a'⌋:ℝ) → p a = p a') :
    (unif Ω).condEntropy p y ≤ 18 * (128 * ε * R) ^ (2 / 3 : ℝ) := by
  let P := unif Ω
  let m := 128 * ε * R
  have hm : 256 * ε ≤ m := by unfold m; nlinarith
  have hm0 : 0 ≤ m := by linarith

  -- Floor error
  let z a := x a + d a
  let c a := carry (z a) (err a)
  have hc : P.expect (fun a => |(c a:ℝ)|) ≤ m := by
    rcases lt_or_ge (16 * ε) b.pitch with h|h
    · simpa [c, he₂ h, carry] using hm0
    · refine le_trans (rough_carry z err b.pitch_pos he₁ (fun u hu => ?_)) (by linarith)
      obtain ⟨g, hg⟩ := even u hu
      refine ⟨g, fun a => Cong.mono ?_ (ticks_le b.w_tick)⟩
      unfold z; rw [(hg a).2, add_right_comm (x a)]
      exact (hg a).1.add (.refl _)


  -- Wrap at the coarse boundary
  obtain ⟨t, ht, hq⟩ : ∃ t : Ω → ℤ,
      P.expect (fun a => |(t a:ℝ)|) ≤ m ∧
        ∀ a a', y a = y a' → t a = t a' →
          Cong (ticks b'.w) (⌊z a⌋:ℝ) (⌊z a'⌋:ℝ) := by
    rcases hw with e|h
    · exact ⟨fun _ => 0, by simpa using hm0, fun a a' hy' _ => by rw [← e]; exact hy a a' hy'⟩
    refine ⟨_, (rough_block x d b.w_pos b.pitch_pos hd hx (fun u hu => by
      obtain ⟨g, hg⟩ := even u hu
      exact ⟨g, fun a => (hg a).1⟩)).trans ?_, ?_⟩
    · calc
        _ ≤ 2 * ((2 * R) * (16 * ε)) := by
          rw [div_eq_mul_one_div]
          gcongr
          · linarith [b.pitch_le_one]
          · exact (div_le_iff₀ b.w_pos).mpr h
        _ ≤ m := by unfold m; nlinarith
    · intro a a' hya e
      have eq : (⌊z a⌋:ℝ) = ⌊z a'⌋ :=
        floor_unique b.w_pos b.w_tick (hy a a' hya) e
      rw [eq]

  -- They predict the finer reading given the coarse one
  have pred : P.Refines (fun a => ((t a, c a), y a)) (fun a => (p a, y a)) := by
    intro a _ a' _ h
    obtain ⟨h, ye⟩ := Prod.mk.inj h
    obtain ⟨te, ce⟩ := Prod.mk.inj h
    refine Prod.ext (hp a a' ye ?_) ye

    have op a : (⌊x a + d a + err a⌋:ℝ) = (⌊z a⌋:ℝ) + c a := by
      unfold c z carry; rw [Int.cast_sub]; ring
    rw [op, op, ce]
    exact (hq a a' ye te).add (.refl _)
  calc
    _ ≤ P.entropy (fun a => (t a, c a)) :=
      sub_le_iff_le_add.mpr (pred.entropy_le.trans (P.entropy_pair_le ..))
    _ ≤ 9 * m ^ (2 / 3 : ℝ) + 9 * m ^ (2 / 3 : ℝ) :=
      (P.entropy_pair_le ..).trans
        (add_le_add (P.entropy_int_le_pow t ht) (P.entropy_int_le_pow c hc))
    _ = _ := by unfold m; ring

end Axis


private lemma floor_shift {u v t : ℝ} (ht : t ∈ ticks 1) {b : Cell} {n n' : b.Noise}
    (h : b.At n (u + t)) (h' : b.At n' (v + t)) :
    b.bin n = b.bin n' ↔ Cong (ticks b.w) (⌊u⌋:ℝ) (⌊v⌋:ℝ) := by
  rw [h.bin_eq h', floor_add_tick u ht, floor_add_tick v ht, Cong, map_add, map_add,
    add_left_inj]
  rfl

variable {ι : Type} [Fintype ι] {b b' : Box ι} {c : Levels b b'}
variable {M C : Type} [Finite M] [Nonempty M] [Finite C] [Nonempty C]

local notation "Ω" => (C × b'.Noise × M)

lemma predict (fine : c.IsFine ε) (a : c.Alignment ε) (he : 0 ≤ ε) (hR : 2 ≤ R)
    (s : M → b.Noise) (s' : M → b'.Noise)
    (step : ∀ m i, ∃ r : ℝ, |r| + 2 ≤ R ∧
      (b i).At (s m i) r ∧ (b' i).At (s' m i) r)
    (f : C → b'.Noise)
    {Y : Type} (y : Ω → Y)
    (refines : ∀ u v : Ω, y u = y v →
      u.1 = v.1 ∧ c.t u.2.1 = c.t v.2.1 ∧
      b.bin (a.piece u.2.1 - s u.2.2 - a.piece (f u.1)) =
        b.bin (a.piece v.2.1 - s v.2.2 - a.piece (f v.1))) :

    (unif Ω).condEntropy
      (fun u => (u.1, b'.bin (u.2.1 - s' u.2.2 - f u.1))) y ≤
        Nat.card ι * (18 * (128 * ε * R) ^ (2 / 3:ℝ)) := by
  let q i (u : Ω) := b'.bin (u.2.1 - s' u.2.2 - f u.1) i
  have sub : (unif Ω).Refines (fun u => ((fun i => q i u), y u))
      (fun u => ((u.1, (fun i => q i u)), y u)) := by
    intro u _ v _ h
    obtain ⟨h, g⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.ext (refines u v g).1 h) g
  refine le_trans ?_ (((unif Ω).condEntropy_joint_le q y).trans ?_)
  · exact sub_le_sub sub.entropy_le le_rfl
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)

  -- Separate off known integer part of coarse controller translation
  choose r hr hs hs' using fun m => step m i
  let x (n : b'.Noise) := (b i).pt (c.k n i)
  let F n := x n + a.frac (c.t n) i
  have P n : (b i).At (a.piece n i) (F n) :=
    ((b i).at_pt _).add (a.at_frac _ _)
  let z (j : C) : ℝ := ⌊F (f j)⌋
  have hz j : z j ∈ ticks 1 :=
    mem_ticks.mpr ⟨⌊F (f j)⌋, (mul_one _).symm⟩

  let d (u : Ω) := a.frac (c.t u.2.1) i - r u.2.2 - (F (f u.1) - z u.1)
  let err (u : Ω) := a.err u.2.1 i - a.err (f u.1) i

  have old (u : Ω) : (b i).At
      ((a.piece u.2.1 - s u.2.2 - a.piece (f u.1)) i)
      (x u.2.1 + d u + -z u.1) := by
    convert! ((P u.2.1).sub (hs u.2.2)).sub (P (f u.1)) using 1
    unfold d F; ring
  have new (u : Ω) : (b' i).At ((u.2.1 - s' u.2.2 - f u.1) i)
      (x u.2.1 + d u + err u +
        (a.int (c.t u.2.1) i - a.int (c.t (f u.1)) i - z u.1)) := by
    convert! ((a.position u.2.1 i).sub (hs' u.2.2)).sub (a.position (f u.1) i) using 1
    unfold d F err x; ring

  apply predict_one (b := b i) (b' := b' i) (fun u => x u.2.1) d err he hR (fine.width i)
    (fun _ => (b i).pt_range _)
  · intro u
    have hz : |F (f u.1) - z u.1| ≤ 1 :=
      let hf := frac_range (F (f u.1))
      (abs_of_nonneg hf.1).trans_le hf.2.le
    unfold d
    refine (abs_sub ..).trans ((add_le_add
      ((abs_sub ..).trans (add_le_add (a.frac_le _ _) le_rfl)) hz).trans ?_)
    linarith only [hr u.2.2]

  · intro u
    exact (abs_sub ..).trans ((add_le_add (a.err_le _ _) (a.err_le _ _)).trans
      (by linarith))
  · intro h u; unfold err
    rw [a.exact' _ i h, a.exact' _ i h, sub_self]
  · intro h hh
    obtain ⟨s, hs⟩ := (b i).exists_at hh
    classical
    let v : b.Noise := Pi.single i s
    let e := c.e.toEquiv
    let shift := Equiv.prodCongr (Equiv.addRight v) (Equiv.refl (c.tile.prod c.offset))
    let g := e.trans (shift.trans e.symm)
    have ge n : c.e (g n) = (c.k n + v, (c.e n).2) := e.apply_symm_apply _
    have gk n : c.k (g n) i = c.k n i + s := by
      rw [k, ge]; simp [v]
    have gt n : c.t (g n) = c.t n := congrArg (fun p => p.2.1) (ge n)
    refine ⟨.prodCongr (.refl C) (.prodCongr g (.refl M)), ?_⟩
    rintro ⟨j, n, m⟩
    have hp : (b i).At (c.k (g n) i) (x n + h) := by
      rw [gk]; exact ((b i).at_pt _).add hs
    refine ⟨hp, ?_⟩
    change d (j, g n, m) = _
    simp only [d, gt]

  · intro u v hy
    obtain ⟨h, _, he⟩ := refines _ _ hy
    exact (floor_shift ((ticks _).neg_mem (hz u.1)) (old u)
      (by simpa only [h] using old v)).mp (congrFun he i)
  · intro u v hy
    obtain ⟨h, e, _⟩ := refines _ _ hy
    exact (floor_shift ((ticks _).sub_mem ((ticks _).sub_mem (a.tick _ _) (a.tick _ _))
      (hz u.1)) (new u)
      (by simpa only [h, e] using new v)).mpr

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels
