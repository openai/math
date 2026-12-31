module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provender
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good.Courses
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Oven.Preheat
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry

open Wall Ordnance Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {p : Pantry A} {b : Buffet} {o : Oven p.I}
    {m : p.V → ℝ} {u : ℝ}

public lemma cash_pow {x} (h : Till.Cash x) (k : ℕ) : Till.Cash (x^k) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q^k, by norm_cast⟩

public lemma Good.load (g : p.Good) : ∃ o, p.Loaded o :=
  Oven.load g.size g.near (g.dim.symm ▸ g.pos) (by rw [Fintype.card_fin,g.dim,portions];omega)

public lemma tight (l : p.Loaded o) : Tight o.tension o.Z := by
  obtain ⟨f,_,h,_⟩ := l.menu zero_lt_one le_rfl le_rfl .one
    ⟨2,by norm_cast⟩
  refine ⟨l.rich,l.holds,fun i ne => ?_⟩
  rw [Oven.tension,← h.t]
  linarith only [f.three ne]

public lemma Range.cash_tau (r : p.Range o b) : Till.Cash b.τ :=
  cash_pow r.wage.inv _

public lemma Range.tune (r : p.Range o b) (g : p.Good)
    (l : p.Loaded o) (c : p.Close m b.δ) :
    ∀ᶠ u in 𝓝[>] 0, Till.Cash u →
    ∃ (f : Flare p.I) (a : Chef p.w f (Fin (portions S.dim))), Tuned o b m u a := by
  obtain ⟨f,M,h,w,d⟩ := l.menu
    (inv_pos.mpr (zero_lt_one.trans_le r.width)) (inv_le_one_of_one_le₀ r.width)
    r.time r.cash.inv (cash_pow r.wage _)
  filter_upwards [l.trials h.toSets] with u t cash
  exact ⟨f,⟨⟨u,p.P,_,fun hu => t _ hu,c.mix,g.law⟩, M,b.B,r.B,r.wage,cash⟩,
    rfl,rfl,rfl,rfl,h,d,w⟩

private lemma window (g : p.Good) (k : b.Good)
    (milk : b.Z * b.q ≤ b.D)
    (late : 2*b.N * p.r.boost ≤ b.B)
    (fast : b.N*b.q ≤ b.B) :
    b.τ * b.cap * b.B * p.r.boost ≤ 1 ∧ b.τ * (b.N*b.W) ≤ 1 := by
  have invoice {x} (le : x ≤ b.B) : b.τ * b.D * b.B * x ≤ 1 := by
    rw [k.waste]
    exact (mul_le_mul_of_nonneg_left le (inv_pos.mpr k.B).le).trans_eq
      (inv_mul_cancel₀ k.B.ne')
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (k.cap_le milk) k.τ.le) k.B.le)
        g.works.boost.le).trans ((le_of_eq (by ring)).trans (invoice late))
  · exact (le_mul_of_one_le_right (mul_pos k.τ (mul_pos k.count k.W)).le
      (one_le_two.trans k.time)).trans ((le_of_eq (by rw [Buffet.W]; ring)).trans
        (invoice fast))

public lemma Good.eventually_range (g : p.Good)
    (dim : b.n = S.dim) (N : b.N = portions S.dim)
    (Z : b.Z = o.Z) (tip : b.hot = o.hot)
    (cash : Till.Cash b.q) :
    ∀ᶠ x in atTop, (b.scale x).Good → Till.Cash x → p.Range o (b.scale x) := by
  have t : Tendsto (fun x => (b.scale x).D) atTop atTop :=
    tendsto_pow_atTop (by omega : 2*b.n+4 ≠ 0)
  filter_upwards [t.eventually (eventually_ge_atTop (b.Z * b.q)),
    eventually_ge_atTop (2*b.N * p.r.boost), eventually_ge_atTop (b.N*b.q)]
    with x a h k good cx
  obtain ⟨low,short⟩ := window g good a h k
  exact ⟨good,dim,N,Z,tip,cash,cx,low,short⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
