module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Sweep debit

The total tariff represents a bound on any eligible test satisfying
the test law. This transfers along Glides with Transmits; to afford a
transfer on all narrows in a debit the current test has to vouch for
the preparation-error reading on all of them.

In particular, affordability survives iterative use of cone triangles
without paying anything for low tails during this argument. The low-tail
estimate itself comes later.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

lemma le_sway (n : ℕ) : 1/16 ≤ sway n :=
  le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (256 * (n+1 : ℝ)))

lemma sway_le (n : ℕ) : sway n ≤ 17/256 := by
  unfold sway
  have : 1 / (256 * (n+1 : ℝ)) ≤ 1/256 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma sway_step (n : ℕ) : sway (n+1) < sway n := by
  unfold sway
  rw [add_lt_add_iff_left]
  exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

variable {X Y : RatSlot} {p : Tests X} {q : Tests Y} {G : Grid}
  {n : ℕ} {e h K D η : ℝ} {A : X.Act} {g : X.Act → ℝ}

lemma Debit.mass (d : Debit p n e h A) : (X.P I).mass A ≤ h := by
  induction d with
  | narrow _ m => exact m
  | cone t _ _ i j => exact ((X.P I).mass_triangle_right t).trans (add_le_add i j)
  | mono _ _ m i => exact i.trans m
  | iso _ a i => exact ((X.P I).mass_iso a.symm).le.trans i

lemma Debit.test (d : Debit p n e h A) (hη : 0 ≤ η) (hg : p η g) (law : TestLaw g) :
    g A ≤ e + η * h := by
  induction d with
  | narrow _ _ all => exact all η g hη hg
  | cone t _ _ i j =>
    refine (law.cone t).trans ((add_le_add i j).trans_eq ?_)
    ring
  | mono _ m l i =>
    exact i.trans (add_le_add m (mul_le_mul_of_nonneg_left l hη))
  | iso _ a i => exact (law.iso a.symm).le.trans i

variable {S : X.Act ⥤ Y.Act} {err : ℝ → X.Act → ℝ}

lemma Glides.slim (g : Glides G n S K) {x : ℝ} (t : Slim X (n+1) x A) :
    Slim Y n x (S.obj A) := by
  obtain ⟨l, u⟩ := t
  have l' := g.base.ge l
  have u' := g.base.low u
  ring_nf at l' u'
  exact ⟨l', u'⟩

lemma Glides.leaf (g : Glides G n S K) (t : Transmits n S err q K D) (hk : K ≤ D)
    {x f : ℝ} (sl : Slim X (n+1) x A) (hf : activeFloor x f) :
    Debit q n (K * err f A) (D * (X.P I).mass A) (S.obj A) :=
  .narrow (g.slim sl)
    ((g.mass A).trans (mul_le_mul_of_nonneg_right hk ((X.P I).mass_nonneg A))) (t sl hf).2

lemma Debit.transfer (d : Debit p (n+1) e h A) (gl : Glides G n S K)
    (t : Transmits n S err q K D)
    (hk : 0 ≤ K) (hd : K ≤ D) (hη : 0 ≤ η) (hg : p η g)
    (v : ∀ f A, err f A ≤ g A) :
    Debit q n (K * (e + η * h)) (D * h) (S.obj A) := by
  induction d with
  | @narrow _ _ A x sl m all =>
    have hf : activeFloor x (x-1/2) := ⟨by linarith, by linarith⟩
    refine (gl.leaf t hd sl hf).mono ?_ (mul_le_mul_of_nonneg_left m (hk.trans hd))
    exact mul_le_mul_of_nonneg_left ((v _ A).trans (all η g hη hg)) hk
  | cone tri _ _ i j =>
    exact (Debit.cone (tri.map gl.exact) i j).mono (by exact le_of_eq (by ring))
      (mul_add ..).symm.le
  | mono _ m l i =>
    exact i.mono (mul_le_mul_of_nonneg_left
      (add_le_add m (mul_le_mul_of_nonneg_left l hη)) hk)
      (mul_le_mul_of_nonneg_left l (hk.trans hd))
  | iso _ a i => exact i.iso (S.mapIso a)

lemma Seeded.debit {L : X.Coef ⥤ Y.Act} {y : ℚ} (s : Seeded L y)
    (hy : y ≤ G.label n + 1) {b : Table} (h : Y.Boxes G.d b) (bare : Bare L q D)
    {M : X.Coef} {x : ℝ} (hp : X.Q.Icc x x M) :
    Debit q n 0 (D * X.Q.mass M) (L.obj M) := by
  refine .narrow (p := x) ?_ (bare.1 M) ?_
  · have ss := s.gap h hy (Nat.zero_le n)
    exact ⟨fun _ lt => ss.ge hp.1 (by linarith only [lt, le_sway n]),
      (Y.P I).low_mono (ss.low hp.2) (by linarith only [le_sway n])⟩
  · intro η g hη hg
    rw [zero_add]
    exact bare.2 η g hη hg M

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
