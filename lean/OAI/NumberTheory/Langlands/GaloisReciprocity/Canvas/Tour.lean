module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Session
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply

/-!
# A stage for the Tiles height theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles
variable {S : Song K} {A : Sky}

variable {J : Static}

structure Tour (C : Score S) where
  side : C.pos = .high
  home : C.D = S.H
  h : Nat.Primes → K
  good : Nat.Primes → Prop
  pnt : ℝ
  cost : ℕ
  pos : 0 < cost
  bound : √S.τ.dim ≤ cost
  dual (i) : ‖C.V.dual i‖ ≤ cost

namespace Tour

variable {C : Score S} (U : Tour C)

abbrev mission : Mission where
  r := C.r
  d := C.d
  good := U.good
  trace p j := (S.τ.char (U.h p ^ j)).re
  pnt := U.pnt
  C := U.cost
  pos := U.pos

variable (M : Mirror K A) {D : District A} (P : Sheet K (.home D))
    (F : Surface A J) (L : Climate J) (t : ℝ)

def stage : Stage U.mission where
  K := A
  D := D
  S := J
  F := F
  threshold := t
  C := L
  v := M.v C
  root i := M.proj (C.V.root i)
  pix := P.pix
  rep := P.rep

lemma frame (m T) :
    Frame.tiles (U.stage M P F L t) S.n m T = P.frame M C m T := by
  unfold Sheet.frame
  rw [U.side]
  rfl

lemma traces [Stabilizers K] (hS : Sung S.τ S.M.c S.freq) : U.mission.Traces S.τ U.h :=
  fun _ _ _ _ => Complex.ext rfl (hS.real _).symm

variable {M}

include U in
private lemma mask (hm : M.Masked S D) (x : K) :
    M.proj x ∈ D.H ↔ x ∈ C.D := by rw [hm, U.home]

lemma spans (hm : M.Masked S D) (hr : M.Reflects S U.h) :
    (U.stage M P F L t).Spans := by
  change ∀ g : A.G, g ∈ D.H → ∃ w : Fin C.r → Fin C.r → ℝ,
      (∀ i j, |w i j| ≤ U.cost) ∧
      ∀ i j, w i ⬝ᵥ M.v C (g * M.proj (C.V.root j)) = if i = j then 1 else 0
  intro g hg
  obtain ⟨x, rfl⟩ := M.surj g
  obtain ⟨d, hd, h⟩ := C.V.rotated_dual ((U.mask hm _).mp hg)
  refine ⟨fun i => (d i).ofLp, fun i j => (Outline.coord_bound _ j).trans
    ((hd i).trans_le (U.dual i)), fun i j => ?_⟩
  rw [← map_mul, hr.v, ← inner_point]
  exact h _ _

lemma hit (hm : M.Masked S D) (hr : M.Reflects S U.h)
    {p : Nat.Primes} (hp : A.good p) (j : ℕ)
    (k g : A.G) (hg : g ∈ D.H) (hy : g * (A.disp p j k).2 ∈ D.H) :
    M.v C (g * (A.disp p j k).2) ⬝ᵥ M.v C g = U.mission.trace p j := by
  obtain ⟨x, rfl⟩ := M.surj g
  obtain ⟨y, rfl⟩ := M.surj k
  let z := y * U.h p ^ j * y⁻¹
  have hd : (A.disp p j (M.proj y)).2 = M.proj z := by
    rw [hr.disp p hp]
    change M.proj ((y * U.h p * y⁻¹)^j) = _
    rw [conj_pow]
  rw [hd, ← map_mul] at hy ⊢
  rw [dotProduct_comm, hr.v, hr.v, ← inner_point,
    C.V.dot_v ((U.mask hm _).mp hg) ((U.mask hm _).mp hy),
    inv_mul_cancel_left]
  change (S.τ.char (y * _ * y⁻¹)).re = (S.τ.char (U.h p ^ j)).re
  unfold URep.char
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

variable [Stabilizers K]

lemma active (hm : M.Masked S D) (hr : M.Reflects S U.h)
    (hS : Sung S.τ S.M.c S.freq) {p : Nat.Primes} (hp : A.good p)
    (j : ℕ) (h : U.mission.trace p j ≠ 0) : A.frob p ^ j ∈ D.H := by
  rw [hr.frob hp, ← map_pow, hm]
  by_contra hn
  exact h (show (S.τ.char _).re = 0 by rw [hS.mask hn]; rfl)

variable {m : ℕ} {T : ℝ} {q : LieQuotient K}

/-- Allow raising mission cost bound and lowering precision. -/
structure Accepts (m : ℕ) (T R : ℝ) : Prop where
  le : R ≤ precision T
  energy (b : Band) (hb : b.Good) (s) : b.cost s m ≤ b.cost s U.cost
  mesh (b : Band) (hb : b.Good) (s) :
    b.cost s m (precision T) ≤ b.cost s U.cost R

omit [Stabilizers K] in
lemma resolution (hs : P.Sharp M C q T) (hd : C.Damped q (precision T))
    {R : ℝ} (hR : R ≤ precision T)
    (s : Side) (b : Band) (hb : b.Good) :
    (U.stage M P F L t).Resolution R s b := by
  have hx (i : P.pane s b) (z : A.Z) (hz : ((P.pix s b).shape i).thick z ≠ 0) :=
    hs.near s hb i (M.up z) (by rw [M.down_up]; exact subset_closure hz)
  refine ⟨hs.supported s hb, hs.rep_mem s hb, fun i z hz => ?_, fun i z hz j => ?_⟩
  · refine (hx i z hz).time.trans (exp_le_exp.mpr ?_)
    have : 0 ≤ precision T := (exp_pos _).le
    linarith
  · exact (Outline.coord_bound _ j).trans
      ((hd.coord (hx i z hz)).trans (exp_le_exp.mpr (neg_le_neg hR)))

variable {F L}

theorem offer (hS : Sung S.τ S.M.c S.freq)
    (hg : ∀ p, U.good p → A.good p)
    (hs : Session q C U.h U.pnt m T F L M)
    {R : ℝ} (ha : U.Accepts m T R) :
    ∃ (D : District A) (P : Sheet K (.home D)),
      let W := U.stage M P F L t
      W.Available t R ∧ W.Mesh R ∧
        (Frame.tiles W S.n m T).Good W.F W.C := by
  obtain ⟨D, hm, hp, P, hP, hG⟩ := hs.home
  refine ⟨D, P, ⟨?_, hs.sampling, rfl⟩,
    ⟨fun s _ hb => (hG.budget s _ hb).1,
      fun s _ hb => (hG.budget s _ hb).2.trans (ha.mesh _ hb s)⟩,
    by rw [U.frame]; exact hG⟩
  refine ⟨hs.sound, hs.climate, hg, hp, ?_, ?_, U.spans _ _ _ _ hm hs.reflects,
    fun p hp j _ => U.active hm hs.reflects hS (hg _ hp) j,
    fun p hp j _ => U.hit hm hs.reflects (hg _ hp) j,
    fun s b hb => U.resolution _ _ _ _ hP hs.damped ha.le _ _ hb,
    fun s _ hb => (hG.energy s _ hb).1,
    fun s _ hb => (hG.energy s _ hb).2.trans (ha.energy _ hb _)⟩
  · show ∀ x : A.G, x ∈ D.H → ∀ j, |M.v C x j| ≤ U.cost
    intro x hx j
    obtain ⟨x, rfl⟩ := M.surj x
    rw [hs.reflects.v]
    exact (Outline.coord_bound _ j).trans
      ((C.V.norm_v ((U.mask hm _).mp hx)).trans_le U.bound)
  · exact fun i => (U.mask hm _).mpr (C.V.root i).2

end Tour

open Filter

private lemma cost_lift {m n k : ℕ} (hn : m+k ≤ n)
    {b : Band} (hb : b.Good) {P R : ℝ} (hR : 0 ≤ R)
    (h : (1+P)^m ≤ (1+R)^m * 2^k)
    (s : Side) :
    b.cost s m P ≤ b.cost s n R := by
  have hd : 2 ≤ (1+R)/b.w := by rw [le_div_iff₀ hb.wp]; linarith [hb.ws]
  apply mul_le_mul_of_nonneg_left _ (hb.vol_pos s).le
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith) hn)
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hd k)
    (pow_nonneg (by linarith) m))
  rw [div_pow, div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (pow_nonneg hb.wp.le _)

lemma Tour.choose (C : Score S) (hc : C.pos = .high) (hd : C.D = S.H)
    (h : Nat.Primes → K) (g : Nat.Primes → Prop) (pnt : ℝ)
    (m : ℕ) (T₀ : ℝ) :
    ∃ U : Tour C, U.h = h ∧ U.good = g ∧ U.pnt = pnt ∧
      (∀ T, U.Accepts m T (precision T)) ∧
      ∀ R : ℝ, 1 ≤ R → ∃ T ≥ T₀, U.Accepts m T R := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1+precision T₀)^m) (by norm_num : (1 : ℝ)<2)
  have hv : ∀ᶠ n : ℕ in atTop, ∀ i, ‖C.V.dual i‖ ≤ n :=
    eventually_all.mpr (fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
  obtain ⟨n, hv', hn, hp, hb⟩ := (hv.and ((eventually_ge_atTop (m+k)).and
    ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (√S.τ.dim)))))).exists
  let U : Tour C := ⟨hc, hd, h, g, pnt, n, hp, hb, hv'⟩
  have he (b : Band) (hb : b.Good) (R : ℝ) (hR : 0 ≤ R) :=
    cost_lift (show m+0 ≤ U.cost from le_trans (by omega) hn) hb (P := R) hR (by simp)
  have ha (T) : U.Accepts m T (precision T) :=
    ⟨le_rfl, fun b hb => he b hb _ le_rfl,
      fun b hb => he b hb _ (exp_pos _).le⟩
  refine ⟨U, rfl, rfl, rfl, ha, fun R hR => ?_⟩
  rcases le_total R (precision T₀) with hr|hr
  · refine ⟨_, le_rfl, hr, (ha T₀).energy, fun b hb =>
      cost_lift hn hb (by linarith) (hk.le.trans ?_)⟩
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · have ht := exp_le_exp.mp (hr.trans (Real.exp_log (by linarith : 0 < R)).symm.le)
    refine ⟨log R/3, by linarith, ?_⟩
    simpa [precision, show 3 * (log R/3) = log R by ring, Real.exp_log (by linarith : 0 < R)] using ha (log R/3)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
