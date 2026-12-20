module

public import OAI.NumberTheory.RankCircuits.Torque.Game.Marker
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Steer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

variable {S : Type*} {n m : ℕ} (d : Recipe) (q : Strip) (j : ℕ)

namespace Loom

variable (p : m ∣ n) (z : Port S (Fin n × Bool)) (b : Port S Bool)

def coarse (p : m ∣ n) : Port (Fin n × Bool) (Fin m) :=
  Port.fst.sub ((Port.full (coarsen p)).sub Port.fst)

def gap (m : ℕ) (s : S) : ℤ :=
  m * (offset d q 0 (z.get s).2 - offset d q j (z.get s).2)

def rail (p : m ∣ n) (z : Port S (Fin n × Bool)) (b : Port S Bool)
    (o : b.Orth z) : Rail S m :=
  Rail.fromPair b (z.sub (coarse p)) (o.sub_right _) (gap d q j z m)
    (by intro s a; rw [gap,gap,o.free])
    (by intro s a; rw [gap, gap, Port.sub_put, Port.get_put]; rfl)

def σ (s : S) : ℝ := eSig d q (z.get s).2
def k (B ε : ℝ) (s : S) : ℤ :=
  kShift d q (if b.get s then 0 else j) B ε (z.get s)

variable (o : b.Orth z)

lemma bit : (rail d q j p z b o).bit = b := by rw [rail,Rail.bit_fromPair]
lemma page : (rail d q j p z b o).page = z.sub (coarse p) :=
  by rw [rail,Rail.page_fromPair]

lemma nav (s : S) (a : Twin m) :
    z.get ((rail d q j p z b o).strip.put s a) =
      ((coarsen p).symm (a.2,(coarsen p (z.get s).1).2), (z.get s).2) := by
  change z.get (b.put ((z.sub (coarse p)).put s a.2) a.1) = _
  rw [o.free,Port.sub_put,Port.get_put]; rfl

lemma nav_b (s : S) (a : Twin m) :
    b.get ((rail d q j p z b o).strip.put s a) = a.1 := by
  change b.get (b.put ((z.sub (coarse p)).put s a.2) a.1) = _
  rw [Port.get_put]

lemma σ_free : (rail d q j p z b o).strip.Free (σ d q z) := by
  intro s a
  rw [σ,nav]
  rfl

lemma wind {r} (t : Teeth m r) (s : S) :
    (rail d q j p z b o).wind r (σ d q z) s =
      σ d q z s * jitter r (z.get s).1 := by
  rw [Rail.wind,page, ← t.jitter_coarsen p (z.get s).1]; rfl

lemma k_affine (B ε : ℝ) : (rail d q j p z b o).Affine (k d q j z b B ε) := by
  intro s
  refine ⟨stroke d n B ε * ((n/m:ℕ) : ℤ)*2, stroke d n B ε *
    (n*2*offset d q j (z.get s).2 + (coarsen p (z.get s).1).2.val*2 + 1 - n), ?_⟩
  rintro ⟨a,i⟩
  rw [k,Rail.node_put,nav,nav_b,kShift]
  change _ = _ * twinZ (gap d q j z m s) _ + _
  simp only [gap,flatten]; push_cast

  cases a
  · rw [twinZ_false, ite_eq_right (by decide)]; ring
  · rw [twinZ_true, ite_eq_left rfl]
    have h : (m:ℤ)*((n:ℤ)/m) = n := by exact_mod_cast Nat.mul_div_cancel' p
    linear_combination
      -2*stroke d n B ε * (offset d q 0 (z.get s).2 - offset d q j (z.get s).2) * h

lemma tax_exp : Real.exp (q.taxLog d) = 2 * d.N / (d.η * q.ℓ) :=
  Real.exp_log (by cash [d.casts,d.jitter,q.pos])

lemma tax_one : 1 ≤ q.taxLog d := by
  rw [← Real.exp_le_exp, tax_exp]
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
  calc
    Real.exp (1/2) * Real.exp (1/2) ≤ 2*2 := by
      gcongr <;> cash [h,Real.exp_pos (1/2)]
    _ ≤ _ := by
      have hd := d.jitter; have hp := q.pos
      have prod : d.η*q.ℓ ≤ (1/10)*(1/10) := by gcongr; exact d.small; exact q.short
      rw [le_div_iff₀ (by positivity)]
      linarith only [d.casts,prod]

private lemma freq :
    (d.integer.choose : ℝ) = (2*d.η)⁻¹ := by
  have h : 2*(d.integer.choose:ℝ) = d.η⁻¹ :=
    (inv_inv _).symm.trans (congrArg _ d.integer.choose_spec.symm)
  rw [mul_inv]
  linear_combination h / 2

lemma offset_abs (hj : 0 < j) (hj' : j ≤ d.N) (u : Bool) :
    |((offset d q 0 u - offset d q j u : ℤ) : ℝ)| = (j+2)/(2*d.η) := by
  rw [offset,offset, ← sub_mul, ← mul_sub, ← neg_sub (beat d j), beat_diff d j hj hj']
  push_cast
  rw [abs_mul, abs_mul, freq, σz_cast]
  cash [eSig_sign d q u,d.jitter]

lemma offset_bounds (hj : 0 < j) (hj' : j ≤ d.N) (u : Bool) :
    let a := |((offset d q 0 u - offset d q j u : ℤ) : ℝ)|
    1 ≤ a ∧ a ≤ Real.exp (q.taxLog d) := by
  rw [offset_abs d q j hj hj', tax_exp]; dsimp only
  have : (j:ℝ) ≤ d.N := by exact_mod_cast hj'
  constructor
  · rw [le_div_iff₀ (by cash [d.jitter])]
    cash [d.small]
  · have D : (j:ℝ)+2 ≤ 3*d.N := by cash [d.casts,this]
    calc
      _ ≤ (3*d.N)/(2*d.η) := by gcongr; cash [d.jitter]
      _ ≤ _ := by
        have hd := d.jitter; have hp := q.pos
        field_simp
        cash [q.short]

lemma rail_gap (hj : 0 < j) (hj' : j ≤ d.N) (s : S) :
    let a := |((rail d q j p z b o).gap s : ℝ)|
    m ≤ a ∧ a ≤ m * Real.exp (q.taxLog d) := by
  obtain ⟨l,r⟩ := offset_bounds d q j hj hj' (z.get s).2
  rw [show (rail d q j p z b o).gap s = gap d q j z m s from rfl, gap,
    Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  constructor
  · exact le_mul_of_one_le_right (by positivity) l
  · gcongr

lemma orth {A : Type*} (x : Port S A) (hx : x.Orth z) (hy : x.Orth b) :
    x.Orth (rail d q j p z b o).strip :=
  hy.pair (hx.sub_right _) (o.sub_right _)

end Loom
end OAI.NumberTheory.RankCircuits.Prism
