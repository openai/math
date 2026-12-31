module

public import OAI.NumberTheory.Langlands.OC.Mat.Budget
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap

/-!
# Reindexing and rescaling ordinary coordinates

For the ordinary data statements of Paper 1, e.g. `amb:scaling`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


/-- A change of ordinary coordinate scale. `c` is the factor used to
scale degrees. -/
structure Reindex (s t : Scale) (c : ℝ) where
  pos : 0 < c
  along : s.ι → t.ι
  filter : Tendsto along s.U t.U
  tendsto : Tendsto (fun i => (t.K (along i) : ℝ) / s.K i) s.U (𝓝 c⁻¹)

namespace Reindex

variable {s t : Scale} {c : ℝ} (r : Reindex s t c)

def same (e : s.ι → t.ι) (hU : Tendsto e s.U t.U)
    (hD : ∀ᶠ i in s.U, t.D (e i) = s.D i) : Reindex s t 1 where
  pos := one_pos
  along := e
  filter := hU
  tendsto := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hD] with i hi
    rw [inv_one, show t.K (e i) = s.K i from congrArg (· ^ 2) hi,
      div_self (by exact_mod_cast (s.K_pos i).ne')]

private def ratio (i : s.ι) : ℝ := (t.K (r.along i) : ℝ) / s.K i

private theorem ratio_pos (i : s.ι) : 0 < r.ratio i :=
  div_pos (Nat.cast_pos.mpr (t.K_pos _)) (Nat.cast_pos.mpr (s.K_pos _))

private theorem ratio_mul (i : s.ι) :
    r.ratio i * s.K i = t.K (r.along i) :=
  div_mul_cancel₀ _ (by exact_mod_cast (s.K_pos i).ne')

private theorem rank_lim (X : Space t) :
    Tendsto (fun i => (Fintype.card (X.basis (r.along i)) : ℝ) /
      (s.K i : ℝ) ^ X.grade) s.U (𝓝 (X.rank * c⁻¹ ^ X.grade)) := by
  refine (((X.tendsto_rank.comp r.filter).mul (r.tendsto.pow X.grade))).congr fun i => ?_
  have hi : (t.K (r.along i) : ℝ) ≠ 0 := by exact_mod_cast (t.K_pos _).ne'
  simp only [Function.comp_apply]
  rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hi)]

abbrev space (X : Space t) : Space s where
  grade := X.grade
  basis i := X.basis (r.along i)
  bound := by
    obtain ⟨C, h⟩ := exists_nat_gt (X.rank * c⁻¹ ^ X.grade)
    refine ⟨C, ?_⟩
    filter_upwards [(r.rank_lim X).eventually (gt_mem_nhds h)] with i hi
    have hp : 0 < (s.K i : ℝ) := Nat.cast_pos.mpr (s.K_pos _)
    exact_mod_cast ((div_lt_iff₀ (pow_pos hp X.grade)).mp hi).le

theorem rank (X : Space t) : (r.space X).rank = X.rank * c⁻¹ ^ X.grade :=
  tendsto_nhds_unique (r.space X).tendsto_rank (r.rank_lim X)

open Divisor

variable {F E : LField} {m n : Divisor t F} {d : Raw t F}

private def raw (d : Raw t F) : Raw s F :=
  fun i v => d (r.along i) v * r.ratio i

private theorem raw_cost (i : s.ι) (v : Place F) :
    r.raw d i v * s.K i = d (r.along i) v * t.K (r.along i) := by
  rw [raw, mul_assoc, ratio_mul]

private theorem tendsto_total (h : m.Rep d) :
    Tendsto (fun i => total (r.raw d i)) s.U (𝓝 (m.deg * c⁻¹)) := by
  refine ((h.deg.comp r.filter).mul r.tendsto).congr fun i => ?_
  rw [Function.comp_apply, total, ← tsum_mul_right]
  exact tsum_congr fun v => mul_assoc _ _ _

private theorem raw_abs : r.raw |d| = |r.raw d| := by
  funext i v
  exact (by rw [abs_mul, abs_of_pos (r.ratio_pos i)] :
    |d (r.along i) v| * r.ratio i = |d (r.along i) v * r.ratio i|)

private theorem tendsto_total_abs (h : m.Rep d) :
    Tendsto (fun i => total |r.raw d i|) s.U (𝓝 (|m|.deg * c⁻¹)) := by
  have H := r.tendsto_total h.abs
  rw [r.raw_abs] at H
  exact H

private theorem valid (h : m.Rep d) : Valid (r.raw d) := by
  refine valid_of_tendsto ?_ (r.tendsto_total_abs h)
  filter_upwards [r.filter.eventually h.valid.raster] with i hi
  refine ⟨hi.finite.subset ?_, ?_⟩
  · exact fun v hv => left_ne_zero_of_mul hv
  · intro v
    rw [r.raw_cost]
    exact hi.values v

def divisor (m : Divisor t F) : Divisor s F := .of (r.raw m.rep)

private theorem rep (h : m.Rep d) : (r.divisor m).Rep (r.raw d) := by
  have h1 : (r.divisor m).Rep _ := (r.valid m.isRep).isRep
  have h2 := (r.valid h).isRep
  have H : r.divisor m = Divisor.of (r.raw d) := by
    rw [h1.eq h2]
    have H := r.tendsto_total_abs (m.isRep.sub h)
    have e : r.raw (m.rep - d) = r.raw m.rep - r.raw d :=
      funext fun _ => funext fun _ => sub_mul _ _ _
    rw [sub_self, abs_zero, deg_zero, zero_mul, e] at H
    exact H
  exact H.symm ▸ h2

theorem degree (m : Divisor t F) : (r.divisor m).deg = m.deg * c⁻¹ :=
  tendsto_nhds_unique (r.rep m.isRep).deg (r.tendsto_total m.isRep)

theorem divisor_add (m n : Divisor t F) :
    r.divisor (m + n) = r.divisor m + r.divisor n := by
  have e : r.raw (m.rep + n.rep) = r.raw m.rep + r.raw n.rep :=
    funext fun _ => funext fun _ => add_mul _ _ _
  have h := r.rep (m.isRep.add n.isRep)
  rw [e] at h
  exact h.unique ((r.rep m.isRep).add (r.rep n.isRep))

theorem divisor_sup (m n : Divisor t F) :
    r.divisor (m ⊔ n) = r.divisor m ⊔ r.divisor n := by
  have e : r.raw (m.rep ⊔ n.rep) = r.raw m.rep ⊔ r.raw n.rep :=
    funext fun i => funext fun _ => max_mul_of_nonneg _ _ (r.ratio_pos i).le
  have h := r.rep (m.isRep.sup n.isRep)
  rw [e] at h
  exact h.unique ((r.rep m.isRep).sup (r.rep n.isRep))

theorem mono (h : m ≤ n) : r.divisor m ≤ r.divisor n := by
  rw [← sup_eq_right] at h ⊢
  rw [← divisor_sup, h]

theorem divisor_pull (h : F ≤ E) (m : Divisor t F) :
    r.divisor (m.pull h) = (r.divisor m).pull h :=
  (r.rep (m.isRep.map _)).unique ((r.rep m.isRep).map _)

theorem divisor_single (v : Place F) (a : ℝ) :
    r.divisor (.single t v a) = .single s v (a / c) := by
  have h := rep_single t v a
  apply (r.rep h).unique
  refine rep_at v (r.valid h).raster ?_ ?_
  · have H := h.coeff v
    rw [coeff_single] at H
    rw [div_eq_mul_inv]
    exact (H.comp r.filter).mul r.tendsto
  · exact .of_forall fun i w hw => by simp [raw, singleRaw, hw]

variable {X Y : Space t}

abbrev matrix (M : Mat X Y F) : Mat (r.space X) (r.space Y) F :=
  fun i => M (r.along i)

theorem budget {M : Mat X Y F} (h : M.Budget m) :
    (r.matrix M).Budget (r.divisor m) := by
  obtain ⟨d, hd, hf⟩ := h.witness
  refine ⟨h.grade, _, r.rep hd, ?_⟩
  filter_upwards [r.filter.eventually hf] with i hi v y x
  rw [raw_cost]
  exact hi _ _ _

theorem admissible {M : Mat X Y F} (h : M.Admissible) :
    (r.matrix M).Admissible :=
  (r.budget h.choose_spec).admissible

end Reindex
end OAI.NumberTheory.Langlands.OC
