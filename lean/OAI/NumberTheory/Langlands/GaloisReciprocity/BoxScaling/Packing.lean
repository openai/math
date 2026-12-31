module

public import Mathlib.Topology.Instances.Real.Lemmas

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Packing for age contraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.BoxScaling
open Filter
open scoped Topology

variable {f : ℝ → ℝ}

/-- If one more strip of width x adds at least D. -/
theorem pack {x y D c : ℝ} (hx : 0 < x) (hy : 2*x < y)
    (nonneg : ∀ z, 0 < z → 0 ≤ f z)
    (step : ∀ z, 0 < z → f z + D ≤ f (z+x))
    (hc : 0 ≤ c) (h : f y ≤ c * y) : D ≤ 3*c*x := by
  have many (u : ℝ) (hu : 0 < u) (n : ℕ) : n*D ≤ f (u+n*x) := by
    induction n with
    | zero => simpa using nonneg u hu
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left ih _).trans (step _ (by positivity))
  let n := ⌊y/x - 1⌋₊
  have hy' : 2 < y/x := (lt_div_iff₀ hx).mpr hy
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ n)
  have nx : (n:ℝ)*x < y :=
    (lt_div_iff₀ hx).mp ((Nat.floor_le (by linarith : 0 ≤ y/x - 1)).trans_lt (by linarith))
  have yn : y ≤ (3*n)*x :=
    (div_le_iff₀ hx).mp (by linarith [show y/x-1 < n+1 from Nat.lt_floor_add_one _])
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith)
  have m := many (y-n*x) (by linarith) n
  rw [sub_add_cancel] at m
  linarith [mul_le_mul_of_nonneg_left yn hc]

/-- Unnormalized superadditivity. -/
def Plus (f : ℝ → ℝ) : Prop :=
  ∀ x y, 0 < x → 0 < y → f x + f y ≤ f (x+y)

theorem Plus.sub (h : Plus f) (c : ℝ) : Plus (fun x => f x - c*x) := by
  intro x y hx hy
  linarith [h _ _ hx hy]

theorem Plus.pack (p : Plus f) {x y c : ℝ} (hx : 0 < x) (hy : 2*x < y)
    (nonneg : ∀ z, 0 < z → 0 ≤ f z)
    (hc : 0 ≤ c) (h : f y ≤ c*y) : f x ≤ 3*c*x :=
  BoxScaling.pack hx hy nonneg (fun _ hz => p _ _ hz hx) hc h

/-- Subdivide a duration into thin windows, improving a quadratic error. -/
theorem lower_of_quad {d : ℝ} (hd : 0 < d) (K c : ℝ)
    (plus : ∀ x y, 0 < x → 0 < y → x+y ≤ d → f x + f y ≤ f (x+y))
    (low : ∀ x, 0 < x → x ≤ d → c*x ≤ f x + K*x^2) : c*d ≤ f d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (K*d^2/ε)
  let m : ℝ := n+1
  let x := d/m
  have hm : 0 < m := by unfold m; positivity
  have hx : 0 < x := by unfold x; positivity
  have mul : m*x = d := mul_div_cancel₀ _ hm.ne'
  have hxd : x ≤ d :=
    by rw [← mul]; exact le_mul_of_one_le_left hx.le (by unfold m; simp)
  have stack (i : ℕ) (hi : (i+1:ℝ)*x ≤ d) : (i+1:ℝ)*f x ≤ f ((i+1:ℝ)*x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hi
      rw [Nat.cast_succ, add_mul, one_mul, add_mul _ 1 x, one_mul]
      exact (add_le_add_left (ih (by linarith)) _).trans
        (plus _ _ (by positivity) hx hi)
  calc
    c*d = m*(c*x) := by rw [mul_left_comm m, mul]
    _ ≤ m*f x + m*(K*x^2) := by rw [← mul_add]; gcongr; exact low _ hx hxd
    _ ≤ f d + ε := by
          apply add_le_add
          · rw [← mul]; exact stack n mul.le
          · apply le_of_mul_le_mul_left _ hm
            have : K*d^2 ≤ m*ε := (div_le_iff₀ hε).mp (by unfold m; linarith)
            rw [← mul] at this
            linarith

/-- Generic age contraction. -/
theorem Plus.rate (h : Plus f) (nonneg : ∀ x, 0 < x → 0 ≤ f x) :
    ∃ c, 0 ≤ c ∧ (∀ x, 0 < x → c*x ≤ f x) ∧
      Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 c) := by
  let r : ℝ → ℝ := fun x => f x / x
  have lb : 0 ∈ lowerBounds (r '' Set.Ioi 0) := by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (nonneg x hx) (le_of_lt hx)
  let c := sInf (r '' Set.Ioi 0)
  have ne := Set.nonempty_Ioi (a := (0:ℝ)) |>.image r
  have low (x) (hx : 0 < x) : c*x ≤ f x :=
    (le_div_iff₀ hx).mp (csInf_le ⟨0, lb⟩ ⟨x, hx, rfl⟩)
  refine ⟨c, le_csInf ne lb, low, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ha.trans_le ((le_div_iff₀ hx).mpr (low x hx))
  · intro b hb
    obtain ⟨_, ⟨y, hy, rfl⟩, hh⟩ :=
      exists_lt_of_csInf_lt ne (by linarith : c < c+(b-c)/4)
    change 0 < y at hy
    have bound := (div_lt_iff₀ hy).mp hh
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < y/2)] with x hx
    have pack := (h.sub c).pack hx.1 (by linarith [hx.2] : 2*x < y)
      (fun z hz => sub_nonneg.mpr (low z hz)) (by linarith : 0 ≤ (b-c)/4) (by linarith)
    apply (div_lt_iff₀ hx.1).mpr
    linarith [mul_pos (sub_pos.mpr hb) hx.1]

variable (F : ℤ → ℝ → ℝ → ℝ)

def Lower (r : ℝ) : Prop := ∀ i a d, 0 < a → 0 < d → r*a*d ≤ F i a d

def excess (r : ℝ) (i : ℤ) (a d : ℝ) : ℝ := F i a d - r*a*d

/-- Packing hypotheses on a local gap function.
Units unnormalized length, at given pitch, age and duration resp.
-/
structure Packs : Prop where
  nonneg (i a d) : 0 < a → 0 < d → 0 ≤ F i a d
  duration (i a) : 0 < a → Plus (F i a)
  /-- Uniformly in ages, almost superadditive at high pitch. -/
  high (d ε) : 0 < d → 0 < ε → ∀ᶠ i in atTop, ∀ a b, 0 < a → 0 < b →
    F i a d + F i b d ≤ F i (a+b) d + ε
  /-- With enough extra age, can cross to high pitch and back,
  monotonically in excess over any global density lower bound. -/
  cross (r) : Lower F r → ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ a b d, 0 < a → 0 < d → a + C*d ≤ b →
      excess F r i a d ≤ excess F r j b d ∧ excess F r j a d ≤ excess F r i b d

variable {F} {r : ℝ}

theorem Lower.excess_nonneg (hr : Lower F r) {i a d} (ha : 0 < a) (hd : 0 < d) :
    0 ≤ excess F r i a d := sub_nonneg.mpr (hr _ _ _ ha hd)

theorem Packs.witness (p : Packs F) :
    ∃ r : ℝ, 0 ≤ r ∧ Lower F r ∧
      ∀ ε : ℝ, 0 < ε → ∃ i a d, 0 < a ∧ 0 < d ∧ excess F r i a d ≤ ε*a*d := by
  let S := {r | Lower F r}
  have zero : 0 ∈ S := fun i a d ha hd => by simpa using p.nonneg i a d ha hd
  have bd (i a d) (ha : 0 < a) (hd : 0 < d) : F i a d / d / a ∈ upperBounds S :=
    fun r hr => (le_div_iff₀ ha).mpr ((le_div_iff₀ hd).mpr (hr i a d ha hd))
  have b : BddAbove S := ⟨_, bd 0 1 1 one_pos one_pos⟩
  refine ⟨sSup S, le_csSup b zero, ?_, ?_⟩
  · intro i a d ha hd
    exact (le_div_iff₀ hd).mp ((le_div_iff₀ ha).mp (csSup_le ⟨0,zero⟩ (bd i a d ha hd)))
  · intro ε hε
    have h : ¬Lower F (sSup S + ε) :=
      fun hh => (not_le.mpr (lt_add_of_pos_right _ hε)) (le_csSup b hh)
    unfold Lower at h
    push Not at h
    obtain ⟨i,a,d,ha,hd,h⟩ := h
    exact ⟨i,a,d,ha,hd, by unfold excess; linarith⟩

/-- Pack in duration at a good pitch `i`, and transfer the resulting upper
bound to *all sufficiently high* pitches at a slightly smaller fixed age. -/
theorem Packs.high_duration (p : Packs F) (hr : Lower F r) {i : ℤ} {a D ε : ℝ}
    (ha : 0 < a) (hD : 0 < D) (he : 0 < ε) (good : excess F r i a D ≤ ε*a*D) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      excess F r j (a/2) d ≤ (6*ε*d)*(a/2) := by
  obtain ⟨C,hC,cr⟩ := p.cross r hr i
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < D/2),
      Ioo_mem_nhdsGT (by positivity : 0 < a/2/C)] with d hd hc
  filter_upwards [cr] with j hj
  have hc' := (lt_div_iff₀ hC).mp hc.2
  refine ((hj _ a _ (by positivity) hd.1 (by linarith)).2).trans ?_
  have plus : Plus (excess F r i a) := (p.duration i a ha).sub (r*a)
  exact (plus.pack hd.1 (by linarith [hd.2]) (fun _ => hr.excess_nonneg ha)
    (by positivity) good).trans (by linarith)

/-- Pack in age at high pitches (uniform step cost tends to zero). -/
theorem Packs.lower_from_high (p : Packs F) (hr : Lower F r) {d x y c b : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hy : 2*x < y) (hc : 0 ≤ c)
    (lo : ∀ᶠ j in atTop, b ≤ excess F r j x d)
    (hi : ∀ᶠ j in atTop, excess F r j y d ≤ c*y) :
    b ≤ 3*c*x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨j,hj,hlo,hhi⟩ := ((p.high d ε hd hε).and (lo.and hi)).exists
  rw [← sub_le_iff_le_add]
  refine pack (f := fun z => excess F r j z d) hx hy
    (fun _ hz => hr.excess_nonneg hz hd) ?_ hc hhi
  intro z hz
  unfold excess at *
  linarith [hj z x hz hx]

theorem tendsto_scale (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => x*a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).mul_const a)),
    eventually_mem_nhdsWithin.mono (fun _ hx => mul_pos hx ha)⟩

/-- Rectangle contraction. All pitches give the same limit density under
simultaneous age and duration contraction in fixed proportion. -/
theorem Packs.rate (p : Packs F) :
    ∃ r : ℝ, 0 ≤ r ∧ Lower F r ∧
      ∀ i A B, 0 < A → 0 < B →
        Tendsto (fun x => F i (x*A) (x*B) / (x*A*(x*B))) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨r,r0,hr,w⟩ := p.witness
  refine ⟨r,r0,hr,?_⟩
  intro i A B hA hB
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    apply hb.trans_le
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc]
    exact hr _ _ _ (by positivity) (by positivity)
  · intro b hb
    obtain ⟨C,hC,cr⟩ := p.cross r hr i
    let M := A+C*B
    have hM : 0 < M := by unfold M; positivity
    have hb' := mul_pos (sub_pos.mpr hb) hA
    obtain ⟨ε,hε,he⟩ := exists_between (div_pos hb' (by positivity : 0 < 18*M))
    have le := (lt_div_iff₀ (by positivity)).mp he
    obtain ⟨k,a,D,ha,hD,good⟩ := w ε hε
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_scale M hM).eventually (Ioo_mem_nhdsGT (by positivity : 0 < a/4)),
      (tendsto_scale B hB).eventually (p.high_duration hr ha hD hε good)]
        with x hx hm hi
    change 0 < x at hx
    have lo : ∀ᶠ j in atTop, excess F r i (x*A) (x*B) ≤ excess F r j (x*M) (x*B) := by
      filter_upwards [cr] with j hj
      exact (hj _ _ _ (by positivity) (by positivity) (by unfold M; linarith)).1
    have est := p.lower_from_high hr (by positivity) hm.1 (by linarith [hm.2])
      (by positivity) lo hi
    unfold excess at est
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [mul_lt_mul_of_pos_left le (by positivity : 0 < x*x*B)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.BoxScaling
