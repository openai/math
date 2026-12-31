module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Wing
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Writing flights with a moving letter

We regard the boxes in a ramp as a cascade. The physical boxes use a
stationary branch of the folded sheet; now we also have a moving letter.
The two letters coincide when tested at low energy. At higher energy we
can trade an order surplus for contact. This is enough to show *exact*
equality of the ramps: cascade comparison does the flag accounting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

open Sight Adic AinfOrder Mesh MT Analysis.Langlands.Square NumberField
open scoped Echo.Console

variable {p : ℕ} [Fact p.Prime] {K : GField}
    {B : Bank} {O : Optic B p .base} (R : Reed O) (m : Marker K.G)

def vane (t : ℝ) := Slots.plate (Set.Ico m.left m.right) Set.univ t

lemma vane_slide (t i : ℝ) (g) :
    vane (m.shift i g) t = slide (-i) (vane m t) := by
  ext z
  simp only [vane,slide,Slots.plate,Marker.left_shift,Marker.right_shift]
  simp [Set.indicator, lt_sub_iff_add_lt]

lemma vane_cap (t : ℝ) (z) : vane m t z ≤ max t 0 := by
  unfold vane Slots.plate
  simp only [Set.indicator]
  split <;> simp

lemma log_floor (p : ℕ) [Fact p.Prime] : 1 / 2 ≤ L p := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine le_trans ?_ (Real.log_le_log (by norm_num) hp)
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
variable (p) in
lemma length_ok : m.right - m.left ≤ L p := by linarith [m.short, log_floor p]

variable (p) in
lemma vane_strip (t) : Strip p (vane m t) :=
  .of_mask (Slots.mask_plate measurableSet_Ico Set.Ico_subset_Icc_self .univ t)
    (narrow_Icc (length_ok p m))

/-- One order for the cascade. -/
def wingbox (x : AinfOrder p K) (n : ℕ) (t : ℝ) :=
  R.listenAt K (x ^ n) (vane m t)

/-- Heat the cascade on a linear ramp. -/
def wingspan (x : AinfOrder p K) (n : ℕ) (t : ℝ) :=
  Echo.stair (wingbox R m x) n (fun j => t * (n-j : ℕ))

variable [Echo.Console B]

lemma cascade {x} (h : R.Degree x 1) :
    Echo.Cascade (wingbox R m x) (m.right - m.left) where
  bound n t := by
    have f := vane_strip p m t
    have e := R.listen_trim f (h.play.pow n) f.toFrame (le_max_right t 0)
      (.of_forall fun z => (min_eq_left (vane_cap _ _ z)).symm)
    unfold wingbox
    rw [← e]
    exact Echo.trim_bound _ (le_max_right t 0)
  mono le r :=
    ((R.slot_dvd (vane_strip ..) (h.play.pow _) (pow_dvd_pow _ le)).trans
      (R.slot_mono (h.play.pow _) (vane_strip ..) (vane_strip ..)
        (.of_forall (Slots.plate_mono _ _ r)))) _
  len n t := by
    rw [wingbox,(h.pow n).len (vane_strip ..),vane,Slots.integral_plate measurableSet_Ico .univ]
    simp [MeasureTheory.Measure.real, sub_nonneg.mp, m.pos.le]
    ring
  drop n t s hs := by
    rw [wingbox,R.listen_drop (vane_strip ..) (h.play.pow _) hs,vane,Slots.peel_plate hs]
    rfl

lemma wingspan_eq {x y} (hx : R.Degree x 1) (hy : R.Degree y 1)
    {r : ℚ} (hr : 0 < r) (hyx : y ∈ boxSlice p x r)
    {t} (ht : 0 ≤ t) (le : t ≤ r * L p * Real.exp m.left)
    (n : ℕ) :
    wingspan R m x n t = wingspan R m y n t := by
  refine (cascade R m hx).ramp_eq (cascade R m hy) ht (fun i j ij _ => ?_)
  have : 0 < j-i := Nat.sub_pos_of_lt ij
  have p0 := L_pos p
  apply R.slot_slice (vane_strip ..) (hx.play.pow _) (hy.play.pow _) (r := (j-i:ℕ) * r)
  · refine ⟨by positivity, fun _ => Slots.energyLE_plate (by positivity) (fun _ h => h.1) ?_⟩
    rw [Rat.cast_mul,Rat.cast_natCast]
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) (j-i))]
  · rw [boxSlice,boxScale_nat_mul _ _ _ hr.le]
    exact Wing.grow hyx (by omega)

variable [BoxBranchAPI] (σ : K →+* Cp p)

lemma wingspan_branch (i : ℕ) (g : K.G) (n : ℕ) (t) :
    wingspan R m (branch p (twistEmb σ (g * m.label)) i) n (t/n) =
    (R.compose σ).ramp (m.shift (i * L p) g).band Set.univ n t := by
  let m' := m.shift (i * L p) g
  let b := branch p (twistEmb σ m'.label)
  unfold wingspan Echo.stair Slots.ramp Slots.step
  refine Finset.sup_congr rfl (fun j _ => Eq.symm ?_)
  rw [show Slots.slope n t j = t / n * (n-j:ℕ) by rw [Slots.slope]; ring]
  dsimp only
  generalize t / (n:ℝ) * (n-j:ℕ) = u
  rw [R.box_block σ _ .univ, Marker.band, R.block_one σ _ (length_ok p m') _ .univ]
  change R.listenAt K (b 0 ^ _) (vane (m.shift _ g) u) = R.listenAt K (b i ^ _) (vane m u)
  rw [vane_slide, ← neg_mul, ← Int.cast_natCast (R := ℝ) i, ← Int.cast_neg]
  apply R.listen_slide (vane_strip ..) _ ((Playable.branch _ _).pow _) ((Playable.branch _ _).pow _)
  rw [map_pow]
  apply Associated.pow_pow
  simpa using (BoxBranchAPI.branch (twistEmb σ m'.label) 0).phi (-i)
omit [Echo.Console B] [BoxBranchAPI] in
private lemma radius {n : ℕ} (hn : 0 < n) (i : ℕ) (l : ℝ) {d t : ℝ}
    (hd : 0 < d) (h : 50 * t ≤ n * Real.exp (l - i * L p) * d) :
    ∃ r : ℚ, 0 < r ∧ (p:ℝ)^i * r ≤ d/2 ∧ t/n ≤ r * L p * Real.exp l := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold Mesh.L at h
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log p0] at h
  have b : 0 < d / (p:ℝ)^i := by positivity
  obtain ⟨r,x,y⟩ := exists_rat_btwn
    (show d / (p:ℝ)^i / 4 < d / (p:ℝ)^i / 2 by linarith)
  refine ⟨r,by exact_mod_cast (show 0 < (r:ℝ) by linarith), ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity), div_right_comm]
    exact y.le
  rw [div_le_iff₀ (by positivity)]
  calc
    t ≤ d / (p:ℝ)^i / 4 * (1 / 2) * Real.exp l * n := by
      rw [show d / (p:ℝ)^i / 4 * (1 / 2) * Real.exp l * n = n * (Real.exp l / (p:ℝ)^i) * d / 8 by ring]
      linarith [show 0 ≤ (n:ℝ) * (Real.exp l / (p:ℝ)^i) * d by positivity]
    _ ≤ _ := by
      have : 0 < (r:ℝ) := by linarith
      gcongr; exact log_floor p

variable {d : Drift p} {q : d.Trial} [O.OK]

lemma flap (f : FrobeniusOK q) (h : Clear q K.G)
    (w : Wing q (twistEmb σ m.label))
    (ρ : Gp p → K.G) (hr : ∀ g x, σ (ρ g x) = g • σ x)
    (n : ℕ) (hn : 0 < n)
    (t u : ℝ) (ht : 0 < t) (hu : u = q.η * t)
    (term : 50 * t ≤ n * Real.exp (m.left - offT q) * q.contact)
    (center : 50 * u ≤ n * Real.exp (m.left - offC q) * q.contact)
    (s : q.Ω) :
    flight (R.compose σ) q ρ m n t u s = wingspan R m (w.x s) n (q.τ s * (t/n)) := by
  have e (s) (i : ℕ) (g) (ma : d.Match (Wing.spot s) i g q.contact)
      (l : ℝ) (hl : 0 < l) (le : 50*l ≤ n * Real.exp (m.left - i * L p) * q.contact) :
      (R.compose σ).ramp (m.shift (i * L p) (ρ g)).band Set.univ n l =
        wingspan R m (w.x s) n (l/n) := by
    rw [← wingspan_branch]
    obtain ⟨_,a,b,c⟩ := radius hn i _ q.contact_pos le
    exact wingspan_eq R m (R.degree_branch ..) (w.degree R _) a
      (w.contact f h _ i g ma _ (fun x => hr g (m.label x)) _ b) (by positivity) c _
  rcases s with _| (x|x)
  · change _ = wingspan R m _ n (q.η * _)
    rw [← mul_div_assoc, ← hu]
    exact e (.inl ()) _ _ q.match_c u (hu.symm ▸ mul_pos q.eta_mem.1 ht) center
  · change _ = wingspan R m _ n (1 * _)
    rw [one_mul]
    exact e (.inr (.inl x)) _ _ (q.match_t x) t ht term
  · change ⊥ = wingspan R m _ n (0 * _)
    refine Eq.symm (le_bot_iff.mp (Echo.stair_le.mpr ?_))
    intro i _
    exact ((cascade R m (w.degree R _)).cold _ (by simp)).le

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
