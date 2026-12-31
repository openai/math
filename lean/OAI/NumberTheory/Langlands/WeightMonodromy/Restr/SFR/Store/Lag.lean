module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain.Law.Saturation
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Stair
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Lag bounds (order recovery from reset) for full periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
variable [Finite Y] [Nonempty Y]

namespace Store

variable (L : Store P s g) {H K : ℝ} {x : Option A → ℝ}
  {p : A} {J : Band Y}
include L
variable {t j l a b c : ℝ}

open Filter Topology in
private theorem closed (hK : 0 ≤ K)
    (hl : 0 ≤ l) (wide : l*s.L ≤ K) (hJ : s.Fits J) (ab : a ≤ b) (U : Sb (P.slab K a b))
    (h : ∀ ε, 0 < ε → U ≤ g K (l+ε) J a b) :
    U ≤ g K l J a b := by
  let V := g K l J a b
  suffices V = U ⊔ V from (sup_eq_right.mp this.symm)
  refine Measured.faithful.sb_eq le_sup_right
    (((len C).sb_mono le_sup_right).antisymm ?_)
  rw [(L.grain hK).exact L.site hl wide hJ ab]
  have lim : Tendsto (fun ε => (b-a) * (s.n * mass (l+ε) J))
      (𝓝[>] 0) (𝓝 ((b-a) * (s.n * mass l J))) := by
    simpa only [ContinuousWithinAt, mass, add_zero] using
      (show Continuous (fun ε => (b-a) * (s.n * mass (l+ε) J))
        from by unfold mass; fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  exact ((len C).sb_mono (sup_le (h ε he)
    ((L.grain hK).mono hl (le_add_of_nonneg_right he.le) le_rfl hJ a b))).trans
    ((L.grain hK).cap (add_nonneg hl he.le) hJ ab)

theorem lag1 (hp : s.addr = some p) (hx : Increment H K (dotOne (some p) t))
    (hj : 0 ≤ j) (hl : 0 ≤ l) (wide : l*s.L ≤ K)
    (ab : a ≤ b) (hc : b-a ≤ (t + l*s.L - j*s.L)*Real.exp c) :
    ((P.shrink H K (dotOne (some p) t)).seg a b).push (g H j (s.period c) a b) ≤
      g K l (s.period c) a b := by
  have e := Real.exp_pos c
  have ok := L.site.fits c
  apply L.closed hx.small hl wide ok ab
  intro ε hε
  -- kernel size at height cut r; use staircase with small mesh
  let u (r : ℝ) := max 0 (l*s.L - (r-a)/Real.exp c)
  have y {r} (ar : a ≤ r) : Increment K (K-u r) (dotOne (some p) (u r)) :=
    .dot _ (le_max_left ..)
      (max_le hx.small (sub_le_self _ (div_nonneg (sub_nonneg.mpr ar) e.le) |>.trans wide))
  refine stair (fun r => P.shrink K (K-u r) (dotOne (some p) (u r))) ab
    (mul_pos (mul_pos hε L.site.pos) e) _ _ (L.sl.slab hx.small).toExact ?_ ?_ ?_ ?_
  · exact fun ar _ => ⟨(L.sl.slab (y ar).small).toExact, (L.sl.action ..).epic (y ar)⟩
  · intro r q ar rq qb
    refine L.ker_mono (y (ar.trans rq)) (y ar) ?_ a b
    intro i
    unfold dotOne u
    split
    · gcongr
    · exact le_rfl
  · intro r ar rb
    rw [← Mor.seq_push, ← Mor.seg_nat _ ar le_rfl, Mor.seq_push,
      (L.grain hx.big).upper hj ok ar rb]
    apply (L.reset2 hp hx (y ar) hj c rb).2
    have hm : (l*s.L - (r-a)/Real.exp c) * Real.exp c ≤ u r * Real.exp c :=
      mul_le_mul_of_nonneg_right (le_max_right ..) e.le
    rw [sub_mul, div_mul_cancel₀ _ e.ne'] at hm
    linarith only [hm, hc]
  · intro r q ar rq qb mesh
    rcases max_choice 0 (l*s.L - (r-a)/Real.exp c) with h|h
    · change u r = 0 at h
      rw [h, sub_zero, dot_zero, (L.sl.action ..).self hx.small, Mor.ker_aid, Mor.push_bot]
      exact bot_le
    · change u r = _ at h
      have bound : q-a ≤ ((l+ε)*s.L - u r)*Real.exp c := by
        rw [h, add_mul, add_comm, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right,
          add_mul, div_mul_cancel₀ _ e.ne']
        linarith only [mesh]
      have pos := add_nonneg hl hε.le
      exact (Mor.push_mono _ ((L.reset hp (y ar) pos c (ar.trans rq)).1 bound)).trans
        ((L.grain hx.small).isSub pos ok le_rfl qb)

omit [Finite Y] [Nonempty Y] in
theorem lag2 (hp : s.addr = some p) (hx : Increment H K (dotOne (some p) t))
    (hj : 0 ≤ j) (hl : 0 ≤ l) (wide : j*s.L ≤ K)
    (ab : a ≤ b) (hc : 2*(b-a) ≤ (j*s.L - t - l*s.L)*Real.exp c) :
    g K l (s.period c) a b ≤
      ((P.shrink H K (dotOne (some p) t)).seg a b).push (g H j (s.period c) a b) := by
  let u := l*s.L + (b-a)/Real.exp c
  have ht : 0 ≤ t := by simpa using hx.nonneg (some p)
  have pos := Real.exp_pos c
  have u0 : 0 ≤ u := add_nonneg (mul_nonneg hl L.site.pos.le)
    (div_nonneg (sub_nonneg.mpr ab) pos.le)
  have lo : b-a ≤ (u - l*s.L)*Real.exp c := by
    rw [show u - l*s.L = _ from add_sub_cancel_left .., div_mul_cancel₀ _ pos.ne']
  have hi : b-a ≤ (j*s.L - (t+u))*Real.exp c := by
    unfold u
    linarith only [hc, div_mul_cancel₀ (b-a) pos.ne']
  have uk : u ≤ K := by
    have m := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr ab).trans hi) pos
    linarith only [m, ht, wide]
  have y := Increment.dot (some p) u0 uk
  exact ((L.reset hp y hl c ab).2 lo).trans ((L.reset2 hp hx y hj c ab).1 hi)

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
