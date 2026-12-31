module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Using macroscopic evaluations

Criteria for pairings, equality, operations and parallelism. Typically estimates
are checked over **any** spectator object in a block (`A : S.C i`), uniformly
per unit length. This of course applies with A the actual block. If different
evaluations are in different layouts, first rewrite to a common refinement using
`← S.spec.refines ...`; similarly for plain flags, `← S.spec.eval_book ...`.
-/

public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel.Session

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type}
  {S : Session U Ω}
  {ι : τ → Type} {L M : S.Layouts ι}

private theorem Clean.total [∀ i, Fintype (ι i)] (h : S.Clean L)
    {a : τ → ℝ} {c} (ha : Tendsto a U.f (𝓝 c)) :
    Tendsto (fun i => ∑ j, len _ ((L i).split.block j).obj * a i) U.f (𝓝 (S.mass * c)) := by
  simp_rw [← Finset.sum_mul]
  exact h.blocks.mul ha

variable [API] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (ι i)]
  {x y z : ∀ i, ι i → BookPoint (Ω i)}

variable (S)

theorem eval_aligns (hL : S.Clean L) (h : S.Aligns L M) (hx : S.Calm x) :
    S.eval L x = S.eval M x :=
  S.spec.refines hL (h.clean hL) h.refines hx

variable {a : τ → ℝ} {c : ℝ}

theorem eval_pair_lower (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i), len _ A * a i ≤
      pairing ((S.P i).book A (x i j)) ((S.P i).book A (y i j))) :
    S.mass * c ≤ pairing (S.eval L x) (S.eval L y) :=
  letI : ∀ i, Fintype (ι i) := fun _ => Fintype.ofFinite _
  le_of_tendsto_of_tendsto (hL.total ha) (S.spec.pair hL hx hy)
    (hp.mono fun _ hi => Finset.sum_le_sum fun j _ => hi j _)

theorem eval_pair_upper (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      pairing ((S.P i).book A (x i j)) ((S.P i).book A (y i j)) ≤ len _ A * a i) :
    pairing (S.eval L x) (S.eval L y) ≤ S.mass * c :=
  letI : ∀ i, Fintype (ι i) := fun _ => Fintype.ofFinite _
  le_of_tendsto_of_tendsto (S.spec.pair hL hx hy) (hL.total ha)
    (hp.mono fun _ hi => Finset.sum_le_sum fun j _ => hi j _)

theorem eval_pair_eq (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      pairing ((S.P i).book A (x i j)) ((S.P i).book A (y i j)) = len _ A * a i) :
    pairing (S.eval L x) (S.eval L y) = S.mass * c :=
  le_antisymm
    (S.eval_pair_upper hL hx hy ha (hp.mono fun _ hi j A => (hi j A).le))
    (S.eval_pair_lower hL hx hy ha (hp.mono fun _ hi j A => (hi j A).ge))

theorem eval_pair_nonneg (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i), -(len _ A * a i) ≤
      pairing ((S.P i).book A (x i j)) ((S.P i).book A (y i j))) :
    0 ≤ pairing (S.eval L x) (S.eval L y) := by
  simpa using S.eval_pair_lower hL hx hy ha.neg (by simpa)

theorem eval_zero (hL : S.Clean L) :
    S.eval L (fun _ _ => 0) = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, ← pairing_self,
    S.eval_pair_eq hL S.calm_zero S.calm_zero
      (tendsto_const_nhds (x := (0 : ℝ))) (.of_forall fun _ _ _ => by simp), mul_zero]

theorem eval_dist_add_le (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y) (hz : S.Calm z)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      dist (coneAdd ((S.P i).book A (x i j)) ((S.P i).book A (y i j)))
        ((S.P i).book A (z i j)) ^ 2 ≤ len _ A * a i) :
    dist (coneAdd (S.eval L x) (S.eval L y)) (S.eval L z) ^ 2 ≤ S.mass * c :=
  letI : ∀ i, Fintype (ι i) := fun _ => Fintype.ofFinite _
  le_of_tendsto_of_tendsto (S.spec.dist_add hL hx hy hz) (hL.total ha)
    (hp.mono fun _ hi => Finset.sum_le_sum fun j _ => hi j _)

theorem eval_dist_le (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      dist ((S.P i).book A (x i j)) ((S.P i).book A (y i j)) ^ 2 ≤ len _ A * a i) :
    dist (S.eval L x) (S.eval L y) ^ 2 ≤ S.mass * c := by
  simpa [S.eval_zero hL] using S.eval_dist_add_le hL hx S.calm_zero hy ha (by simpa)

theorem eval_add_approx (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y) (hz : S.Calm z)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      dist (coneAdd ((S.P i).book A (x i j)) ((S.P i).book A (y i j)))
        ((S.P i).book A (z i j)) ^ 2 ≤ len _ A * a i) :
    coneAdd (S.eval L x) (S.eval L y) = S.eval L z := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm
    ((S.eval_dist_add_le hL hx hy hz ha hp).trans_eq (mul_zero _)) (sq_nonneg _)

theorem eval_add (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y) (hz : S.Calm z)
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      coneAdd ((S.P i).book A (x i j)) ((S.P i).book A (y i j)) = (S.P i).book A (z i j)) :
    coneAdd (S.eval L x) (S.eval L y) = S.eval L z :=
  S.eval_add_approx hL hx hy hz tendsto_const_nhds (hp.mono fun _ hi _ _ => by simp [hi])

theorem eval_eq (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      dist ((S.P i).book A (x i j)) ((S.P i).book A (y i j)) ^ 2 ≤ len _ A * a i) :
    S.eval L x = S.eval L y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm ((S.eval_dist_le hL hx hy ha hp).trans_eq (mul_zero _)) (sq_nonneg _)

theorem eval_congr (hL : S.Clean L) (hx : S.Calm x)
    (h : ∀ᶠ i in U.f, x i = y i) :
    S.eval L x = S.eval L y :=
  S.eval_eq hL hx
    (hx.mono (h.mono fun _ hi _ => by rw [hi]))
    tendsto_const_nhds (h.mono fun _ hi _ _ => by simp [hi])

theorem eval_opp (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y)
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      ConeOpposite ((S.P i).book A (x i j)) ((S.P i).book A (y i j))) :
    ConeOpposite (S.eval L x) (S.eval L y) :=
  (S.eval_add hL hx hy S.calm_zero (hp.mono fun _ hi j A => by
    rw [Book.map_zero]
    exact hi j A)).trans (S.eval_zero hL)

theorem eval_parallel (hL : S.Clean L) (hx : S.Calm x) (hy : S.Calm y) (hz : S.Calm z)
    (hp : ∀ᶠ i in U.f, ∀ j (A : S.C i),
      ConeParallel ((S.P i).book A (x i j)) ((S.P i).book A (y i j))
        ((S.P i).book A (z i j))) :
    ConeParallel (S.eval L x) (S.eval L y) (S.eval L z) := by
  let : ∀ i, Fintype (ι i) := fun _ => Fintype.ofFinite _
  refine ⟨S.eval_opp hL hx hy (hp.mono fun _ hi j A => (hi j A).opp), ?_⟩
  refine tendsto_nhds_unique ((S.spec.pair hL hz hx).add (S.spec.pair hL hz hy)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp] with i hi
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_eq_zero (fun j _ => (hi j _).eq)).symm

/-! ## Plain score versions -/

variable {u v w : ∀ i, BookPoint (Ω i)}

theorem eval_triv (hu : S.Mild u) :
    S.eval S.triv (fun i _ => u i) = S.book u :=
  S.spec.eval_book S.clean_triv hu

theorem book_pair_lower (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i), len _ A * a i ≤
      pairing ((S.P i).book A (u i)) ((S.P i).book A (v i))) :
    S.mass * c ≤ pairing (S.book u) (S.book v) := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_pair_lower S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_pair_upper (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      pairing ((S.P i).book A (u i)) ((S.P i).book A (v i)) ≤ len _ A * a i) :
    pairing (S.book u) (S.book v) ≤ S.mass * c := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_pair_upper S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_pair_eq (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      pairing ((S.P i).book A (u i)) ((S.P i).book A (v i)) = len _ A * a i) :
    pairing (S.book u) (S.book v) = S.mass * c := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_pair_eq S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_pair_nonneg (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i), -(len _ A * a i) ≤
      pairing ((S.P i).book A (u i)) ((S.P i).book A (v i))) :
    0 ≤ pairing (S.book u) (S.book v) := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_pair_nonneg S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_dist_add_le (hu : S.Mild u) (hv : S.Mild v) (hw : S.Mild w)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      dist (coneAdd ((S.P i).book A (u i)) ((S.P i).book A (v i)))
        ((S.P i).book A (w i)) ^ 2 ≤ len _ A * a i) :
    dist (coneAdd (S.book u) (S.book v)) (S.book w) ^ 2 ≤ S.mass * c := by
  rw [← S.eval_triv hu, ← S.eval_triv hv, ← S.eval_triv hw]
  exact S.eval_dist_add_le S.clean_triv hu.calm hv.calm hw.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_dist_le (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 c))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      dist ((S.P i).book A (u i)) ((S.P i).book A (v i)) ^ 2 ≤ len _ A * a i) :
    dist (S.book u) (S.book v) ^ 2 ≤ S.mass * c := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_dist_le S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_add_approx (hu : S.Mild u) (hv : S.Mild v) (hw : S.Mild w)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      dist (coneAdd ((S.P i).book A (u i)) ((S.P i).book A (v i)))
        ((S.P i).book A (w i)) ^ 2 ≤ len _ A * a i) :
    coneAdd (S.book u) (S.book v) = S.book w := by
  rw [← S.eval_triv hu, ← S.eval_triv hv, ← S.eval_triv hw]
  exact S.eval_add_approx S.clean_triv hu.calm hv.calm hw.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_add (hu : S.Mild u) (hv : S.Mild v) (hw : S.Mild w)
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      coneAdd ((S.P i).book A (u i)) ((S.P i).book A (v i)) = (S.P i).book A (w i)) :
    coneAdd (S.book u) (S.book v) = S.book w := by
  rw [← S.eval_triv hu, ← S.eval_triv hv, ← S.eval_triv hw]
  exact S.eval_add S.clean_triv hu.calm hv.calm hw.calm
    (hp.mono fun _ hi _ => hi)

theorem book_eq (hu : S.Mild u) (hv : S.Mild v)
    (ha : Tendsto a U.f (𝓝 0))
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      dist ((S.P i).book A (u i)) ((S.P i).book A (v i)) ^ 2 ≤ len _ A * a i) :
    S.book u = S.book v := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_eq S.clean_triv hu.calm hv.calm ha
    (hp.mono fun _ hi _ => hi)

theorem book_opp (hu : S.Mild u) (hv : S.Mild v)
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      ConeOpposite ((S.P i).book A (u i)) ((S.P i).book A (v i))) :
    ConeOpposite (S.book u) (S.book v) := by
  rw [← S.eval_triv hu, ← S.eval_triv hv]
  exact S.eval_opp S.clean_triv hu.calm hv.calm
    (hp.mono fun _ hi _ => hi)

theorem book_parallel (hu : S.Mild u) (hv : S.Mild v) (hw : S.Mild w)
    (hp : ∀ᶠ i in U.f, ∀ (A : S.C i),
      ConeParallel ((S.P i).book A (u i)) ((S.P i).book A (v i))
        ((S.P i).book A (w i))) :
    ConeParallel (S.book u) (S.book v) (S.book w) := by
  rw [← S.eval_triv hu, ← S.eval_triv hv, ← S.eval_triv hw]
  exact S.eval_parallel S.clean_triv hu.calm hv.calm hw.calm
    (hp.mono fun _ hi _ => hi)

theorem book_zero : S.book (fun _ => 0) = 0 := by
  rw [← S.eval_triv S.mild_zero]
  exact S.eval_zero S.clean_triv

theorem book_scale (hu : S.Mild u) {t : ℝ} (ht : 0 ≤ t) :
    dilate t (S.book u) = S.book (fun i => (u i).scale t) := by
  rw [← S.eval_triv hu, ← S.eval_triv (hu.scale ht)]
  exact S.spec.scale S.clean_triv hu.calm ht

theorem book_congr (hu : S.Mild u) (h : ∀ᶠ i in U.f, u i = v i) :
    S.book u = S.book v :=
  S.book_eq hu (hu.mono (h.mono fun _ hi => by rw [hi]))
    tendsto_const_nhds (h.mono fun _ hi _ => by simp [hi])

theorem book_energy [Panel.BookAPI]
    (ha : Tendsto (fun i => (S.P i).rate * (u i).energy) U.f (𝓝 c)) :
    pairing (S.book u) (S.book u) = S.mass * c := by
  have hu : S.Mild u := .of_energy (ha.eventually (ge_mem_nhds (lt_add_one c)))
  apply S.book_pair_eq hu hu ha
  exact .of_forall fun i A => by rw [pairing_self, Book.dist_zero_sq, book_rate, mul_assoc]

end OAI.NumberTheory.Langlands.Panel.Session
