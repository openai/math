module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Trophy

/-!
# The complementary fee
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

variable {ι : Type} {M : Farm O} {N : Farm P} {f : N.Map M}
  {p : Lantern M ι} {I : QIdeal M.space} {D : EStamp N.gd}

namespace Spark

variable (s : Spark p f D) (d : Prize f I D)

def ratio : ℚ := (f.layer.e : ℕ) / (s.degree : ℚ)

lemma ratio_pos : 0 < s.ratio :=
  div_pos (Nat.cast_pos.mpr f.layer.e.pos) (Nat.cast_pos.mpr s.positive)

def complement : VDivR N.param := s.ratio • VDivR.scalar _ - d.fee

lemma d_val (y : N.param.Touch) (b : D.stamp.L.Frame y.x) :
    y.eval d.fee = y.A.val (y.A.ι (D.stamp.e.app y.x b.vec)) := by
  rw [Prize.fee, y.eval_of, ← D.stamp.coeff_sec]
  exact d.vert.extends_sec.height _ y.hx b.dual

lemma v_pow {k : Type} [CommRing k] (A : ValEnv k) {x : A.K} (hx : x ≠ 0) (n : ℕ) :
    A.val (x^n) = n * A.val x := by
  induction n with
  | zero => simp [A.val_one]
  | succ n ih =>
    rw [pow_succ, A.val_mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma complement_eval (y : N.param.Touch) :
    0 ≤ y.eval (s.complement d) ∧
    (y.center ∉ s.c.zeroSet → y.eval (s.complement d) = 0) := by
  obtain ⟨b⟩ := QC.Line.Frame.nonempty D.stamp.L y.x
  let u := b.coeff (s.c.eval y.x)
  let v : y.A.R := D.stamp.e.app y.x b.vec
  have h : (y.A.ι u * y.A.ι v)^s.degree =
      y.A.ι (N.param.val y.x)^(f.layer.e : ℕ) := by
    rw [← map_mul, ← map_pow, ← map_pow]
    unfold u v
    rw [← D.stamp.app_frame]
    exact congrArg _ (s.pow y.x)
  have k := (map_ne_zero_iff _ y.A.inj).mpr y.hx
  have hn : y.A.ι u * y.A.ι v ≠ 0 := by
    intro e
    rw [e, zero_pow s.positive.ne'] at h
    exact pow_ne_zero _ k h.symm
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hn
  have he := congrArg y.A.val h
  rw [v_pow _ hn, v_pow _ k, y.norm, mul_one, y.A.val_mul hu hv] at he
  have eq : y.eval (s.complement d) = y.A.val (y.A.ι u) := by
    rw [complement, map_sub, map_rat_smul, y.eval_scalar, d_val d y b, sub_eq_iff_eq_add,
      ratio, Rat.smul_def, mul_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rw [div_eq_iff (Nat.cast_ne_zero.mpr s.positive.ne'), mul_comm]
    exact he.symm
  rw [eq]
  refine ⟨y.A.val_nonneg hu, fun e => (y.A.val_eq_zero_iff hu).mpr ?_⟩
  rw [s.c.zeroSet_eq, Set.notMem_compl_iff] at e
  exact not_not.mp ((s.c.point_mem_nonvanishing_frame b
    ⟨IsLocalRing.maximalIdeal _, inferInstance⟩).mp e)

def patch (i) := (s.r i).nonvanishing

variable [ClimateAPI S] (n : N.Climate)
include n

lemma complement_eff : VDivR.Eff (s.complement d) := by
  obtain ⟨Y⟩ := n.rows
  apply Y.eff ((((VDivR.eff_scalar _).smul s.ratio_pos.le).rational).sub d.eff.rational)
  intro i
  exact (s.complement_eval d _).1

lemma cover_complement :
    N.supp (s.complement d) ⊆ ⋃ i, s.patch i := by
  intro x h
  rcases s.cover x with a | ⟨i, b⟩
  · obtain ⟨y, e⟩ := n.center x
    have hpos := (y.center_mem n.good.toRegular (s.complement_eff d n)).mp (e.symm ▸ h)
    exact (hpos.ne' ((s.complement_eval d y).2 (e.symm ▸ a))).elim
  · rw [QC.Sec.zeroSet_eq, Set.notMem_compl_iff] at b
    exact Set.mem_iUnion.mpr ⟨i, b⟩

lemma fractions :
    f.transplant.Fractions (fun i => (p.L i).cls) (fun i => (p.s i).nonvanishing)
      d.fee (s.complement d) s.patch where
  eff := d.eff
  complement := s.complement_eff d n
  total := ⟨s.ratio, s.ratio_pos, by rw [complement]; abel⟩
  shade i := by
    refine ⟨1, zero_lt_one, _, ?_, p.twist f D i, rfl, s.r i, s.inv i, rfl⟩
    rw [one_smul, sub_eq_add_neg, d.cl]
    change EPicR.pull f.special.gdMap (EPicR.cls _) + _ = _
    rw [EPicR.pull_cls, Lantern.twist, ELine.cls_mul, map_add]
    rfl
  cover := s.cover_complement d n
  product i := by
    ext x
    have h := s.good i (x := x)
    rw [← d.supp_sec n.good.toRegular,
      QC.Sec.zeroSet_eq (p.s i), Set.notMem_compl_iff,
      QC.Sec.zeroSet_eq (s.r i), Set.notMem_compl_iff, and_comm] at h
    exact h

end Spark

lemma lantern {l : ι → EPic M.special.gd} {U}
    (h : ∀ i, (l i).Cut (U i)) :
    ∃ p : Lantern M ι, l = (fun i => (p.L i).cls) ∧ U = (fun i => (p.s i).nonvanishing) := by
  choose L e sec using h
  choose s inv k using sec
  exact ⟨⟨L, s, inv⟩, (funext e).symm, (funext k).symm⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
