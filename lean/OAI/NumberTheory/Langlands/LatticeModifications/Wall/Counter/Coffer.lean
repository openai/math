module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map

/-!
# Paying for a script post

Utilities at a single healthy counter for setting up a pair of
complementary depth directions and checking that we can afford the
first one.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open AG Collapse

variable {R : Roster} {S : Shape R}
variable {σ τ : Type} [Finite σ] [Finite τ]
variable {P : Counter S σ} {Q : Counter S τ}

lemma Healthy.le_hor_v (h : Q.Healthy) {v : Q.E} {y : τ → ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : 0 ≤ r)
    (hw : Q.L y - r • Q.M.cl (Q.costs.eCost v) ∈ Q.M.special.gd.weak) :
    Q.cone.Le (r • Q.desk.v v) (Q.hor y) := by
  apply h.nn.mpr
  refine ⟨?_,?_,?_⟩
  · simpa using hy
  · rw [map_sub,fee_hor,map_smul,fee_v,smul_neg,zero_sub,neg_neg]
    exact (Q.costs.eff v).effective.smul hr
  · rwa [map_sub,H_hor,map_smul,H_v]

lemma Healthy.fits_hor (h : Q.Healthy) {x y : τ → ℝ} {r : ℝ}
    (hxy : ∀ i, |r * x i| ≤ y i) : Q.cone.Fits (r • Q.hor x) (Q.hor y) := by
  have step {z} (hz : z ≤ y) : Q.cone.Le (Q.hor z) (Q.hor y) :=
    h.nn.mpr (by rw [← map_sub]; exact h.hor_silver (sub_nonneg.mpr hz))
  rw [← map_smul]
  refine ⟨step (fun i => (le_abs_self _).trans (hxy i)), ?_⟩
  rw [← map_neg]
  exact step (fun i => (neg_le_abs _).trans (hxy i))

lemma Map.Good.zeroOn_hor {f : P.Map Q} (g : f.Good) (h : Q.Healthy)
    {x y} (e : Q.L (f.wd x) = Q.L y) :
    Q.desk.ZeroOn [Q.desk.top]
      ((g.deskHom h).poly (P.desk.deriv (P.hor x)) - Q.desk.deriv (Q.hor y)) := by
  rw [Desk.Hom.poly_deriv]
  change Q.desk.ZeroOn _ (Q.desk.deriv (f.vec (P.hor x)) - _)
  have sub (x y) : Q.desk.deriv x - Q.desk.deriv y = Q.desk.deriv (x-y) := by
    rw [Desk.deriv, Desk.deriv, Desk.deriv, map_sub, map_sub]
  rw [f.vec_hor, sub, ← map_sub]
  refine .line ?_
  rw [desk_trivial, H_hor, map_sub, e, sub_self]
  intro _ _ _ _ _ _
  exact map_zero _

/-- Receipt for a bounded fee. Includes the rest of the depth.
No disjointness between the two parts! -/
structure Coffer (Q : Counter S τ) (n : ℕ+) where
  v : Q.E
  w : Q.E
  total : v + w = (n:ℕ) • Q.desk.top

namespace Coffer
variable {n : ℕ+}

def price (c : Q.Coffer n) := Q.costs.eCost c.v

lemma covers (c : Q.Coffer n) : Dom Q.desk.top (c.w + c.v) := by
  rw [add_comm,c.total]
  exact Dom.of_nsmul _ n.2

lemma price_compl (c : Q.Coffer n) :
    Q.costs.eCost c.w = (n:ℕ) • VDivR.scalar _ - c.price := by
  rw [eq_sub_iff_add_eq, add_comm,price,← map_add,c.total,map_nsmul]
  rw [show Q.desk.top = Q.costs.scalar from rfl, Costs.eCost_scalar]

theorem exists_coffer (h : Q.Healthy) {d} (hd : VDivR.Eff d)
    (hd' : VDivR.Eff ((n:ℕ) • VDivR.scalar Q.M.param - d)) :
    ∃ c : Q.Coffer n, c.price = d := by
  obtain ⟨v,rfl⟩ := h.full.range_eCost hd
  obtain ⟨w,e⟩ := h.full.range_eCost hd'
  refine ⟨⟨v,w,h.full.eCost_inj ?_⟩,rfl⟩
  rw [map_add,e,map_nsmul,show Q.desk.top = Q.costs.scalar from rfl, Costs.eCost_scalar]
  abel

lemma share (h : Q.Healthy) {a b c : Q.Coffer n} (eq : c.price = a.price + b.price) :
    c.v = a.v + b.v ∧ a.w = c.w + b.v := by
  constructor <;> apply h.full.eCost_inj <;> rw [map_add]
  · exact eq
  · rw [price_compl,price_compl,eq,price,price]
    abel

variable {f : P.Map Q} (g : f.Good) (h : Q.Healthy)
variable (e : f.fee (VDivR.scalar _) = VDivR.scalar _)
include e

/-- Coffer in the target for a transported receipt. -/
def transport (c : P.Coffer n) : Q.Coffer n where
  v := g.depth h c.v
  w := g.depth h c.w
  total := h.full.eCost_inj (by
    rw [← map_add,c.total,g.eCost_depth,map_nsmul,map_nsmul,map_nsmul,
      show P.desk.top = P.costs.scalar from rfl, show Q.desk.top = Q.costs.scalar from rfl,
      Costs.eCost_scalar, Costs.eCost_scalar,e])

lemma price_transport (c : P.Coffer n) : (transport g h e c).price = f.fee c.price :=
  g.eCost_depth h _

lemma transferred {a : P.Coffer n} {b : Q.Coffer n} (eq : f.fee a.price = b.price) :
    (g.deskHom h).depth a.v = b.v ∧ (g.deskHom h).depth a.w = b.w := by
  have E : (transport g h e a).price = b.price := (price_transport ..).trans eq
  exact ⟨h.full.eCost_inj E, h.full.eCost_inj
    (((transport g h e a).price_compl.trans (by rw [E])).trans b.price_compl.symm)⟩

end Coffer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
