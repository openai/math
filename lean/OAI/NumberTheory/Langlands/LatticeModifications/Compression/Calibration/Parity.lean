module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Gauges
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Smooth wave separation by block parity

As in `heat:speed`, use the outer blocks to detect a shift by a
block with fair random sign. The second parity bit toggles between
the two signs. This parity bit
has pairing log 2 with the unshifted outer-block reading and zero with
the shifted one. This gives displacement (here we use the pairing
directly rather than adding a probe bit).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration

open EN Lab

variable {H : Geo finiteKit} {w : ℝ}


private lemma parity_test (g : Good H w) {L : Lab finiteKit}
    (e : Gate (L.prod M) (L.prod M)) (odd : L → M)
    (toggle : ∀ t, odd (e (t, false)).1 ≠ odd (e (t, true)).1) :
    let x : State H (L.prod M) := anchor H L 1 ⊗ₑ 0
    √w / 2 ≤ dist x (push e x) := by
  intro x
  -- Coordinates old tile, parity of new tile.
  let f (a : L.prod M) : L.prod M := (a.1, odd (e a).1)
  have inj : Function.Injective f := by
    rintro ⟨t, v⟩ ⟨u, v'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    cases v <;> cases v'
    · rfl
    · exact (toggle t h).elim
    · exact (toggle t h.symm).elim
    · rfl
  let f' : Gate (L.prod M) (L.prod M) :=
    ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), trivial⟩
  let p : Piece (L.prod M) L := ⟨M, e.symm.trans f'⟩
  let q : Piece (L.prod M) M := p.compl
  have qval (a) : q a = odd a.1 := by
    change odd (e (e.symm a)).1 = _
    rw [e.apply_symm_apply]
  have push_eq : push e x = tag H p := by
    rw [show x = _ from (tag_fst H L M).symm]
    refine push_tag H e _ _ (fun a b => ?_)
    change a.1 = b.1 ↔ (e.symm (e a)).1 = (e.symm (e b)).1
    rw [e.symm_apply_apply, e.symm_apply_apply]

  have h₁ : pairing x (tag H q) = rate H M := by
    rw [show x = _ from (tag_fst H L M).symm]
    exact pairing_tag_of_factor _ _ _ (fun a b hab => by
      rw [qval, qval]; exact congrArg odd hab)
  rw [push_eq]
  have d := abs_pairing_sub_le x (tag H p) (tag H q)
  rw [h₁, pairing_tag_compl, sub_zero, abs_of_nonneg (rate_nonneg ..), ←dist_tag_zero_sq H q] at d
  have lo : √w / 2 ≤ dist (tag H q) 0 := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [div_pow, Real.sq_sqrt g.pos.le, dist_tag_zero_sq, g.rate]
    have l : (1:ℝ) / 2 ^ 2 ≤ Real.log (Nat.card M) := by
      rw [show (Nat.card M : ℝ)=2 from by change (Nat.card Bool:ℝ)=2;simp]
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left l g.pos.le
  rw [sq] at d
  exact lo.trans (le_of_mul_le_mul_right d ((half_pos (Real.sqrt_pos.mpr g.pos)).trans_le lo))


section Tile
variable {b b' : Box Unit} (p : b.Cut b')

private def layout :
    Gate ((p.levels.tile.prod M).prod (b.noise.lab.prod p.levels.offset)) (b'.noise.lab.prod M)
    where
  toEquiv := {
    toFun z := (p.join (z.2.1, z.1.1, z.2.2), z.1.2)
    invFun z :=
      let x := p.join.symm z.1
      ((x.2.1, z.2), x.1, x.2.2)
    left_inv x := by simp
    right_inv x := by simp
  }
  isMap' := trivial

private lemma pad_layout (x : State H b.noise.lab) :
    (p.levels.pad H 1 M).app (x ⊗ₑ 0) =
      push (layout p) ((anchor H _ 1 ⊗ₑ 0) ⊗ₑ x ⊗ₑ 0) := by
  rw [Levels.pad_app, ← tile_id_eq]
  simp only [tile_push, tile_tens]
  rw [mul_comm _ (tile _ (0:State H M)), mul_assoc, mul_assoc]
  rfl

private def stepGate (d : Bool → p.Tile) :
    Gate (p.levels.tile.prod M) (p.levels.tile.prod M) where
  toEquiv := {
    toFun (z : p.Tile × M) := ((z.1 : p.Tile) + d z.2, z.2)
    invFun (z : p.Tile × M) := ((z.1 : p.Tile) - d z.2, z.2)
    left_inv (z : p.Tile × M) := Prod.ext (add_sub_cancel_right z.1 (d z.2)) rfl
    right_inv (z : p.Tile × M) := Prod.ext (sub_add_cancel z.1 (d z.2)) rfl
  }
  isMap' := trivial


private def bit {n : ℕ} (t : Fin n) : Bool := decide (t.val % 4 < 2)

private lemma flip {n : ℕ} [NeZero n] (h : 4 ∣ n) (t u : Fin n) (hu : u.val = 1) :
    bit (t + -u) ≠ bit (t + u) := by
  let z := t + -u
  rw [show t + u = z + (u + u) from by unfold z; abel]
  change bit z ≠ _
  have v : (u + u).val = 2 := by rw [Fin.val_add_eq_ite];split_ifs <;> omega
  simp only [bit, Fin.val_add_eq_ite, v, Ne, decide_eq_decide]
  split_ifs <;> omega


private lemma pad_shift (g : Good H w) (four : 4 ∣ (p ()).tiles.val)
    (s : Scale) (hb : b'.Supports (some (smooth s)))
    (j : ℤ) (hj : s.step j = (b ()).w) (x : State H b.noise.lab) :
    let y := (p.levels.pad H 1 M).app (x ⊗ₑ 0)
    √w / 2 ≤ dist y (push (b'.wind (some (smooth s)) j) y) := by
  let u : p.Tile := fun | () => ⟨1, by have := (p ()).tiles.pos;omega⟩
  let d (v : Bool) := if v then u else -u
  have move (t : p.Tile) (v : Bool) (k : b.Noise) (o : p.Offset) :
      p.join (k, t + d v, o) = p.join (k, t, o) + j • b'.kick (some (smooth s)) v := by
    funext i
    cases i
    rw [Pi.add_apply, Pi.smul_apply, p.join_apply, p.join_apply, Pi.add_apply]
    have h := at_pace hb j v ()
    simp only [Compression.pace, smooth, Smooth.offset, Smooth.sign, ite_true, id_eq,
      mul_one, hj] at h
    cases v with
    | true =>
      exact (p ()).tile_add (t ()) (u ()) _ _ (by simpa [u, smooth] using h)
    | false =>
      have h' := (p ()).tile_add (t () + -u ()) (u ()) (k ()) (o ())
        (y:=-(j • b'.kick (some (smooth s)) false ()))
        (by simpa [u, smooth] using h.neg)
      rw [neg_add_cancel_right] at h'
      rw [h', neg_add_cancel_right];rfl

  have e : (layout p).trans (b'.wind (some (smooth s)) j) =
      ((stepGate p d).prod (.refl _)).trans (layout p) := by
    apply Gate.ext
    rintro ⟨⟨t, v⟩, k, o⟩
    exact Prod.ext (move t v k o).symm rfl
  dsimp only
  rw [pad_layout, ← push_trans, e, push_trans, push_prod, push_refl,
    dist_push, dist_tens_tens_right]
  exact parity_test g (stepGate p d) (fun t : p.Tile => bit (t ()))
    (fun t => flip four (t ()) (u ()) rfl)

end Tile

variable [ReadingComparisonResults]


private lemma block {K : ℕ+} (e : (32768:ℝ) ^ 3 = K.val)
    (g : Good H w) (s : Scale) (sd : K.val ≤ s.d.val)
    {c c' : Cell} (p : c.line.Cut c'.line) (four : 4 ∣ (p ()).tiles.val)
    (bins : c.bins = K) (depth : c.depth = c'.depth) (div : den (some s) ∣ c'.depth) :
    (1:ℝ) / 4 ≤ K.val * s.d.val * pace H w s c' := by
  have err : 640 * dimCost Unit * ((K.val:ℝ)⁻¹) ^ (1 / 3:ℝ) ≤ 1 / 16 := by
    rw [Real.inv_rpow (by positivity), ← e, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num [dimCost]
  let ε := (K.val:ℝ)⁻¹
  have hp : 0 ≤ ε := by unfold ε; positivity
  have hk : (1:ℝ) ≤ K.val := by exact_mod_cast K.pos
  have width : c.w = K.val := by rw [← bins]
  have f := p.fine hp
    (fun _ => .inr (show 1 ≤ ε * c.w by rw [width];exact (inv_mul_cancel₀ (by positivity)).ge))
    (fun _ => .inl depth)


  let u := some (smooth s)
  have hb : c'.line.Supports u := support div
  let y := (p.levels.pad H 1 M).app (c.line.thermal H 1 ⊗ₑ 0)
  let z := c'.line.W H u 1 0
  have near : dist z y ≤ (1 / 8) * √w := by
    have raw := Box.raw_near g zero_le_one hb 0
    have r : (timing u).radius ≤ ε :=
      inv_anti₀ (one_pos.trans_le hk) (by exact_mod_cast sd)
    rw [Box.Z_zero, mul_one] at raw
    have none_sup (c : Cell) : c.line.Supports (M:=M) none := by simp [Box.Supports]
    have wave := Levels.wave g zero_le_one hp (inv_le_one_of_one_le₀ hk) f
      (none_sup _) (none_sup _) 0 (by simp)
    rw [Box.W_none, Box.W_none, mul_one] at wave
    have mono : 640 * dimCost Unit * (timing u).radius ^ (1 / 3:ℝ) ≤ 1 / 16 := by
      have dc : 0 < dimCost Unit := by unfold dimCost; positivity
      have := (timing u).radius_pos
      refine le_trans ?_ err
      gcongr
    exact (dist_triangle ..).trans ((add_le_add raw wave).trans
      (by linear_combination √w * mono + √w * err))


  let j : ℤ := K.val * s.d.val * s.q.val
  have step : s.step j = K.val := by
    unfold j Scale.step Scale.η; push_cast; field_simp
  let a := c'.line.wind u j
  have lo : √w / 2 ≤ dist y (push a y) :=
    pad_shift p g four s hb j (step.trans width.symm) _
  have hi : dist z (push a z) ≤ K.val * s.d.val * c'.line.cadence H u 1 := by
    unfold a z
    rw [Box.push_W, zero_add]
    refine (g.stride _ _ zero_le_one 0 j).1.trans (le_of_eq ?_)
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by unfold j; positivity)]
    rw [show timing u = s from rfl, ← s.beat_eq, mul_assoc _ s.η]
    rw [show s.η * j = _ from step, mul_comm _ (K.val:ℝ)]
  rw [pace, ←mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr g.pos)]
  have h := dist_triangle4 y z (push a z) (push a y)
  rw [dist_comm y z, dist_push] at h
  linear_combination lo + h + hi + 2 * near


open _root_.Filter Topology

lemma speed_ge (g : Good H w) (s : Scale)
    (sd : (32768:ℝ) ^ 3 ≤ s.d.val) :
    ((4:ℝ) * 32768 ^ 3)⁻¹ ≤ speed H w s := by
  obtain ⟨K, e⟩ : ∃ K : ℕ+, (32768:ℝ) ^ 3 = K.val :=
    ⟨⟨32768 ^ 3, by positivity⟩, by change _ = ((32768 ^ 3 : ℕ) : ℝ); norm_num⟩
  have d : K.val ≤ s.d.val := by
    rw [e] at sd
    exact_mod_cast sd
  let x (n : ℕ) := cells n (some s)
  let t n := (4:ℕ+) * (x n).bins
  let y n : Cell := ⟨K * t n, (x n).depth⟩
  have big r : ∀ᶠ n in atTop, Big (den (some s)) r (y n) := by
    filter_upwards [big_cells (some s) r] with n hn
    exact ⟨hn.support, hn.bins.trans (by
      have dvd : (x n).bins ∣ (y n).bins :=
        dvd_mul_of_dvd_right (dvd_mul_left ..) _
      exact_mod_cast Nat.le_of_dvd (y n).bins.pos (PNat.dvd_iff.mp dvd)), hn.depth⟩
  have a : (1:ℝ) / 4 ≤ K.val * s.d.val * (speed H w s / s.d.val) := by
    refine ge_of_tendsto (((cal_pace g s).tendsto y big).const_mul _) ?_
    filter_upwards [big 1] with n hn
    let c : Cell := ⟨K, (y n).depth⟩
    let p : c.line.Cut (y n).line := fun _ => ⟨t n, 1, rfl, (mul_one _).symm⟩
    exact block e g s d p (dvd_mul_right ..) rfl rfl hn.support

  rw [e, ← one_div, div_le_iff₀' (by positivity)]
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity)] at a
  linarith only [a]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration
