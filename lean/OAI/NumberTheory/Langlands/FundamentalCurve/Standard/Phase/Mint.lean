module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Veil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Solid

/-!
# Uniform depth through rank approximations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

open Tower Filter
open scoped _root_.Topology

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]

/-- A specified vector of floor bounds for a rational operator in
the high word ring. -/
structure Floor (b : Nat.Primes → ℝ) (x : B.model.R) : Prop where
  rat : T.high.score.rat x
  bound {p z} : T.high.circles.over p z → ↑(b p) ≤ T.high.score.depth z x

namespace Floor
variable {T} {b c : Nat.Primes → ℝ} {x y : B.model.R}

lemma sub (a : Floor T b x) (d : Floor T b y) : Floor T b (x - y) where
  rat := T.high.score.rat_sub a.rat d.rat
  bound i := by
    rw [sub_eq_add_neg]
    refine le_trans (le_min (a.bound i) ?_) (T.high.score.depth_add _ a.rat (T.high.score.rat_neg d.rat))
    rw [T.high.score.depth_neg _ d.rat]
    exact d.bound i
lemma mul (a : Floor T b x) (d : Floor T c y) : Floor T (b+c) (x*y) where
  rat := T.high.score.mul.rat a.rat d.rat
  bound i := by
    rw [Pi.add_apply,EReal.coe_add]
    exact (add_le_add (a.bound i) (d.bound i)).trans (T.high.score.mul.depth _ a.rat d.rat)

lemma move (a : Floor T b x) (p) : Floor T b (B.model.move p x) where
  rat := (T.high.score.pres_move p).rat_iff.mpr a.rat
  bound i := by rw [(T.high.score.pres_move p).depth _ a.rat]; exact a.bound i

lemma tr (a : Floor T b x) (z : T.Z) : Floor T (z.scale • b) (T.high.score.tr z x) where
  rat := T.high.score.rat_tr z a.rat
  bound i := by
    rw [T.high.score.depth_tr _ _ a.rat,Pi.smul_apply,smul_eq_mul,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (a.bound (T.high.circles.action i z))
      (by exact_mod_cast (TimeGroup.scale_pos z).le)

variable [T.ApertureRules]

theorem iff_pole : Floor T b x ↔ T.high.score.rat x ∧
    ∀ p (e : Evaluations B p), (T.ambientAperture e).pole (-b p) x := by
  constructor
  · intro h
    refine ⟨h.rat,fun p e => ?_⟩
    rw [T.high.center_pole e h.rat,EReal.coe_neg,neg_neg]
    exact h.bound (T.high.center_over e)
  · rintro ⟨r,a⟩
    refine ⟨r,fun i => ?_⟩
    obtain ⟨e,rfl⟩ := T.high.over_iff.mp i
    specialize a _ e
    rwa [T.high.center_pole e r,EReal.coe_neg,neg_neg] at a
theorem hard [T.Sized] [T.Fabric] [T.high.Table] {S : Cof}
    (h : Floor T b x) (z : ∀ p ∈ S.val, b p = 0) : T.canvas.Hard S x := by
  refine ⟨h.rat, fun {p _} _hp i => ?_, fun _ p => ⟨_, fun _ => h.bound⟩⟩
  simpa only [z _ _hp,EReal.coe_zero] using! h.bound i

end Floor

section Dyads
omit [∀ L : T.Level, L.CompactLaws]


/-- Closed additive condition on pairs of operators, with explicit
rank-limit criterion. -/
structure Receives (r : B.model.R → B.model.R → Prop) : Prop where
  sub {x y z w} : r x y → r z w → r (x-z) (y-w)
  lim {x y} (a b : ℕ → B.model.R) : (∀ n, r (a n) (b n)) →
    Tendsto (fun n => T.high.score.rank (a n - x)) atTop (𝓝 0) →
    Tendsto (fun n => T.high.score.rank (b n - y)) atTop (𝓝 0) →
    r x y

/-- Approximation. -/
def fog (r : B.model.R → B.model.R → Prop) (x y : B.model.R) : Prop :=
  ∀ ε, 0 < ε → ∃ a b, r a b ∧
    T.high.score.rank (a-x) ≤ ε ∧ T.high.score.rank (b-y) ≤ ε

variable {T} {r : B.model.R → B.model.R → Prop} {x y : B.model.R}
theorem exactFog (h : r x y) : fog T r x y :=
  fun _ p => ⟨x,y,h,by simpa using p.le,by simpa using p.le⟩

theorem receives_fog (s : ∀ {x y z w}, r x y → r z w → r (x-z) (y-w)) :
    Receives T (fog T r) where
  sub {x y z w} h k ε p := by
    obtain ⟨a,b,h,h₁,h₂⟩ := h _ (half_pos p)
    obtain ⟨c,d,k,k₁,k₂⟩ := k _ (half_pos p)
    have bound {x y z w}
        (m : T.high.score.rank (x-y) ≤ ε/2) (n : T.high.score.rank (z-w) ≤ ε/2) :
        T.high.score.rank (x-z-(y-w)) ≤ ε := by
      rw [show x-z-(y-w) = (x-y) + -(z-w) by abel]
      refine (T.high.score.rank_add ..).trans ?_
      rw [T.high.score.rank_neg]
      exact (add_le_add m n).trans (add_halves _).le
    exact ⟨_,_,s h k, bound h₁ k₁,bound h₂ k₂⟩
  lim a b h m n ε p := by
    obtain ⟨i,y,z⟩ := ((m.eventually (gt_mem_nhds (half_pos p))).and
      (n.eventually (gt_mem_nhds (half_pos p)))).exists
    obtain ⟨c,d,k,k₁,k₂⟩ := h i _ (half_pos p)
    have bound {x y z} (m : T.high.score.rank (x-y) ≤ ε/2)
        (n : T.high.score.rank (y-z) < ε/2) : T.high.score.rank (x-z) ≤ ε :=
      sub_add_sub_cancel x y z ▸
      (T.high.score.rank_add (x-y) (y-z)).trans ((add_le_add m n.le).trans (add_halves _).le)
    exact ⟨_,_,k,bound k₁ y,bound k₂ z⟩
theorem fog_series (h : fog T r x y) :
    ∃ a b : ℕ → B.model.R, (∀ n, r (a n) (b n)) ∧
      Tendsto (fun n => T.high.score.rank (a n - x)) atTop (𝓝 0) ∧
      Tendsto (fun n => T.high.score.rank (b n - y)) atTop (𝓝 0) := by
  obtain ⟨u,-,p,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a b k m n using fun i => h _ (p i)
  exact ⟨a,b,k,squeeze_zero (fun _ => T.high.score.rank_nonneg _) m l,
    squeeze_zero (fun _ => T.high.score.rank_nonneg _) n l⟩

end Dyads

structure Chip (v : Finset B.pool.I) (b : Nat.Primes → ℝ) (k : T.K) (x y : B.model.R) : Prop where
  mem : x ∈ B.model.onWord v
  floor : Floor T b x
  turn : T.high.score.tr (1,k) x = y

lemma chip_fog (v b k) : Receives T (fog T (Chip T v b k)) :=
  receives_fog fun h m => ⟨sub_mem h.mem m.mem,h.floor.sub m.floor,
    by rw [T.high.score.tr_sub _ h.floor.rat m.floor.rat,h.turn,m.turn]⟩

variable [T.ApertureRules]

theorem cash [ResolutionAPI false] [B.R.Spot] {v b k} {x y : B.model.R}
    (mem : x ∈ B.model.onWord v) (r : T.high.score.rat x) (h : fog T (Chip T v b k) x y) :
    Chip T v b k x y := by
  obtain ⟨a,c,d,l,m⟩ := fog_series h
  refine ⟨mem,Floor.iff_pole.mpr ⟨r,fun p e => ?_⟩,?_⟩
  · obtain ⟨w,rfl⟩ := B.pool.exists_word v
    exact closedPole T e _ w mem r a (fun i => (d i).mem)
      (fun i => (Floor.iff_pole.mp (d i).floor).2 _ e) l
  · let z := T.high.score.tr (1,k) x
    have l₀ : Tendsto (fun i => T.high.score.rank (z-c i)) atTop (𝓝 0) :=
      l.congr fun i => by
        rw [← neg_sub (c i) z, T.high.score.rank_neg,← (d i).turn]
        rw [show z = T.high.score.tr (1,k) x by rfl,
          ← T.high.score.tr_sub _ (d i).floor.rat r,
          T.high.score.rank_tr _ (T.high.score.rat_sub (d i).floor.rat r)]
    apply sub_eq_zero.mp
    apply T.high.score.rank_eq_zero.mp
    refine le_antisymm ?_ (T.high.score.rank_nonneg _)
    rw [← add_zero (0 : ℝ)]
    apply ge_of_tendsto' (l₀.add m)
    exact fun i => by simpa using (T.high.score.rank_add (z-c i) (c i-y))

variable [T.Sized] [T.Fabric] [T.high.Table]

theorem background [ResolutionAPI false] [B.R.Spot] [T.WireTransition] (hv : Veil T)
    {S : Cof} {v b} (zero : ∀ p ∈ S.val, b p = 0)
    {x : B.model.R} (mem : x ∈ B.model.onWord v) (r : T.high.score.rat x)
    (h : ∀ k, fog T (Chip T v b k) x x) : T.right.OK S.val x :=
  (T.hard_iff (scalar T hv r fun k => (cash T mem r (h k)).turn)).mpr
    ((cash T mem r (h 1)).floor.hard zero)

theorem receives_builds (gens : Set B.model.R) :
    Receives T (fun x _ => T.canvas.Builds gens x) := by
  let A := Algebra.adjoin B.k gens
  let r := fun x (_ : B.model.R) => x ∈ A
  have : (fun x (_ : B.model.R) => T.canvas.Builds gens x) = fog T r := by
    funext x y
    apply propext
    have sym (a) : T.high.score.rank (x - a) = T.high.score.rank (a-x) := by
      rw [← neg_sub a x,T.high.score.rank_neg]
    constructor
    · intro h ε p
      obtain ⟨a,m,g⟩ := h ε p
      exact ⟨a,y,m,(sym _).symm.trans_le g,by simpa using p.le⟩
    · intro h ε p
      obtain ⟨a,_,m,g,_⟩ := h ε p
      exact ⟨a,m,(sym _).trans_le g⟩
  exact Eq.mpr (congrArg (Receives T) this) (receives_fog fun h m => A.sub_mem h m)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
