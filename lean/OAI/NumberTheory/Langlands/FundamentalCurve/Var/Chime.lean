module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Unfurl

/-!
# Price calibration
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {ι : Type}

variable [HeraldTheorem] [SurfaceTheorem]

namespace Arc
variable (D)

lemma pattern_mass (p : Matching w) {X}
    (hx : D.Legal (D.Mat w.shape) X) (pd : M.PD (p.one M X)) :
    D.mass (D.pattern p) X = D.success p X := by
  obtain ⟨n,i,h⟩ := hx.exists_at
  rw [h.weight hx (D.formula_pattern _),Rule.weight]
  apply (div_eq_iff (D.jewel.positive h.green).ne').mpr
  exact ((HeraldTheorem.herald D).base h.green p i.a h.cov pd).trans (mul_comm ..)

/-- Sector rank formula. -/
def level (r : Roster w E ι) (j : ι) (X : M.Sq w.pos) :=
  D.success (r.mat j) X * rk (r.enter j).range

variable {r : Roster w E ι} {s : Finset ι}

/-- Prices for uncharged carrier. -/
def bill (r : Roster w E ι) (s : Finset ι) (X : M.Sq w.pos)
    (x : M.Probe w.pos) (t : ℝ) :=
  ∑ j ∈ s, D.level r j X * max (t + M.eval ((r.mat j).price M X) (M.square x)) 0

lemma runner_mass (a : r.Apart s) {X}
    (hx : D.Legal (D.Mat w.shape) X) (pd : ∀ j ∈ s, M.PD ((r.mat j).one M X)) :
    D.mass (D.runner r s) X = ∑ j ∈ s, D.level r j X := by
  obtain ⟨n,i,h⟩ := hx.exists_at
  rw [h.weight hx (D.anchored_runner a).formula,Rule.weight,D.width_runner a]
  rw [div_eq_iff (D.jewel.positive h.green).ne', Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [(HeraldTheorem.herald D).base h.green _ i.a h.cov (pd j hj),level]
  ring

end Arc

namespace Voice.Audible
variable [PriceTheorem]

lemma runner_price (v : V.Audible) {r : Roster w E ι} {s : Finset ι}
    (a : r.Apart s) {X : M.Sq w.pos} {x : M.Probe w.pos}
    (pd : ∀ j ∈ s, M.PD ((r.mat j).one M X))
    {R} (leg : D.Legal ((D.Mat w.shape).plus .leaf) (M.attach X (M.col x) R))
    (t : ℝ) {k : ℝ} (pk : 0 < k) (hk : t + M.rent R ≤ k) :
    V.price X (M.col x) t [(k.toNNReal,D.runner r s)] = D.bill r s X x t := by
  obtain ⟨p,l,col⟩ := v.key
  obtain ⟨u,sale⟩ := v.sale _ _ _ l hk pk
  obtain ⟨n,i,h⟩ := leg.exists_at
  let b := (Machine.Emb.plus _ _).trans i
  let f := (sndA ..).trans i.a
  have ei : D.cov i = M.attach X (M.col x) R := h.cov
  have X0 : (D.L.cov n).submatrix b.a b.a = X :=
    congrArg (fun z => z.submatrix Sum.inl Sum.inl) ei
  have R0 : (D.L.cov n).submatrix f f = R :=
    congrArg (fun z => z.submatrix Sum.inr Sum.inr) ei
  have cross : (D.L.cov n).submatrix b.a f = M.col x :=
    congrArg (fun z => z.submatrix Sum.inl Sum.inr) ei
  have q : (D.L.cov n * D.L.query (u.plug f)).submatrix b.a id = M.col x := by
    rw [D.L.query_plug,sale.query,col,M.mul_eye,M.mul_entry]; exact cross
  have eq : t + M.rent R - D.cost n (V.col p) f = t := by
    rw [Arc.cost,col,R0,M.var_eye,add_sub_cancel_right]
  have tt : 1 + M.a * D.L.charge u.stamp -
      M.rent (M.var (D.L.cov n) (D.L.query (u.plug f))) = t := by
    rw [D.L.query_plug,sale.query,sale.width, ← M.var_submatrix]; exact eq
  have away : ∀ j d, f j ≠ b.a d := fun _ _ e => by cases i.a.injective e
  have an := D.anchored_runner a
  rw [v.key_price col _ (by simpa [CutTilt.Uses] using an.formula) leg h]
  have e := sale.penalty an b h.green f away
  rw [eq] at e
  rw [tune,e,D.width_runner a,
    div_eq_iff (D.jewel.positive h.green).ne', Arc.bill, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  erw [(HeraldTheorem.herald D).probe h.green (u.plug f) (r.mat j) b.a x X0
    (pd j hj) q sale.individual tt, Arc.level]
  ring

end Voice.Audible
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
