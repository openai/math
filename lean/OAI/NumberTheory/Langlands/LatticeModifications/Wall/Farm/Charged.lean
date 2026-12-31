module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Tiny
public import OAI.NumberTheory.Langlands.AG.Rows
import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen

/-!
# Paying for strict positivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open LinearAlgebra.Langlands

open AG Filter Topology

variable {R : Roster} {S T : Shape R} {O : Layer S} {P : Layer T}
  {M : Farm O} {N : Farm P}

/-- Positive after a vertical fee correction. -/
def Charged (M : Farm O) (w : EPicR M.special.gd) : Prop :=
  ∃ d, w - M.cl d ∈ M.special.gd.positive

namespace Charged

variable {w w' : EPicR M.special.gd} {t : ℝ}

lemma of_positive (h : w ∈ M.special.gd.positive) : M.Charged w :=
  ⟨0, by simpa⟩

lemma add (h : M.Charged w) (h' : M.Charged w') : M.Charged (w+w') := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨d',hd'⟩ := h'
  refine ⟨d+d',?_⟩
  rw [map_add, add_sub_add_comm]
  exact M.special.gd.positive.add_mem hd hd'

lemma smul (h : M.Charged w) (ht : 0 < t) : M.Charged (t • w) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨t • d,?_⟩
  rw [map_smul, ← smul_sub]
  exact M.special.gd.positive.smul_mem ht hd

lemma add_weak (h : M.Charged w) (h' : w' ∈ M.special.gd.weak) :
    M.Charged (w+w') := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  rw [add_sub_right_comm]
  exact PointedCone.add_mem_algInterior hd h'

private lemma approx (d) (h : w - t • M.cl d ∈ M.special.gd.positive) :
    ∃ d', RealCoeff.Rational d' ∧ w - M.cl d' ∈ M.special.gd.positive := by
  induction d using RealCoeff.inductionOn generalizing t w with
  | add a b i j =>
    rw [map_add, smul_add, ← sub_sub] at h
    obtain ⟨b',hb,h⟩ := j h
    rw [sub_right_comm] at h
    obtain ⟨a',ha,h⟩ := i h
    refine ⟨b'+a',hb.add ha,?_⟩
    rwa [map_add, ← sub_sub]
  | smul r a i =>
    rw [map_smul, smul_smul] at h
    exact i h
  | of' a =>
    have cont : Tendsto (fun z => t - z) (𝓝 t) (𝓝 0) :=
      sub_self t ▸ (tendsto_const_nhds (x := t)).sub tendsto_id
    let v := M.cl (RealCoeff.of a)
    have ev := cont.eventually (PointedCone.eventually_algInterior h v)
    obtain ⟨x,y,⟨hx,hy⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
    obtain ⟨q,lt,gt⟩ := exists_rat_btwn (hx.trans hy)
    have hq := sub (Set.mem_Ioo.mpr ⟨lt,gt⟩)
    change w - t • v + (t - (q:ℝ)) • v ∈ M.special.gd.positive at hq
    rw [sub_smul, ← add_sub_assoc, sub_add_cancel] at hq
    refine ⟨_,(RealCoeff.rational_of a).smul q,?_⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul]
    exact hq

lemma rational (h : M.Charged w) :
    ∃ d, RealCoeff.Rational d ∧ w - M.cl d ∈ M.special.gd.positive := by
  obtain ⟨d,hd⟩ := h
  exact approx (t := 1) d (by simpa)

lemma eff (h : M.Charged w) (r : M.param.Rows) :
    ∃ d, VDivR.Eff d ∧ w - M.cl d ∈ M.special.gd.positive := by
  obtain ⟨d,hd,h⟩ := h.rational
  obtain ⟨_,he⟩ := r.bounded hd.neg
  exact ⟨_,he,by rw [map_sub,map_nsmul,M.cl_scalar]; simpa⟩

end Charged

namespace Transplant

variable {f : M.Transplant N}

lemma virtue_of_positive {w d}
    (h : EPicR.pull f.map w - N.cl d ∈ N.special.gd.positive) :
    f.Virtue d := by
  intro v hv
  obtain ⟨r,hr,hv⟩ := hv (-w)
  have := PointedCone.add_mem_algInterior h
    (show EPicR.pull f.map (r • v + -w) ∈ N.special.gd.weak from GD.weak_pull f.map hv)
  rw [map_add,map_smul,map_neg,add_comm (r • _), ← add_assoc, sub_add_eq_add_sub,
    add_neg_cancel, zero_sub, add_comm, ← sub_eq_add_neg] at this
  replace := N.special.gd.positive.smul_mem (inv_pos.mpr hr) this
  rw [smul_sub,inv_smul_smul₀ hr.ne'] at this
  exact ⟨_, inv_pos.mpr hr, this⟩

lemma relative_of_charged (f : M.Transplant N) (r : N.param.Rows) {w}
    (h : N.Charged (EPicR.pull f.map w)) :
    ∃ d, VDivR.Eff d ∧ f.Virtue d := by
  obtain ⟨_, hd, h⟩ := h.eff r
  exact ⟨_, hd, virtue_of_positive h⟩

lemma Virtue.charged {w d} (v : f.Virtue d) (o : f.OK)
    (h : M.Charged w) : N.Charged (EPicR.pull f.map w) := by
  obtain ⟨e,h⟩ := h
  obtain ⟨ε, -, h⟩ := v h
  refine ⟨f.fee e + ε • d,?_⟩
  rw [map_sub] at h
  rwa [map_add,o.cl,map_smul,← sub_sub]

end Transplant
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
