module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.PairDist
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Replica samples for attainment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C]

/-- Cut after a positive spectator Y. -/
structure Sample (S : WireSys C) (X : C) where
  Y : C
  pos : 0 < S.mass Y
  p : S.pred (X ⊗ₒ Y)

variable {S : WireSys C} {X : C}

namespace Sample

/-- Average relative rank. -/
def avg (a : S.Sample X) : ℝ := rk a.p / S.mass a.Y

/-- Relative error. -/
def err (a : S.Sample X) (x : S.pred X) : ℝ :=
  dist (S.ten.cyl a.Y x) a.p / S.mass a.Y

/-- Normalized replica distance. -/
def D (a b : S.Sample X) : ℝ :=
  S.replicaDist a.p b.p / (S.mass a.Y * S.mass b.Y)

/-- Join after passing to common extension. -/
def join (a b : S.Sample X) : S.Sample X where
  Y := a.Y ⊗ₒ b.Y
  pos := by rw [mass_tensor]; exact mul_pos a.pos b.pos
  p := S.ten.cyl12 _ a.p ⊔ S.ten.cyl13 _ b.p

/-- Meet after passing to common extension. -/
def meet (a b : S.Sample X) : S.Sample X where
  Y := a.Y ⊗ₒ b.Y
  pos := by rw [mass_tensor]; exact mul_pos a.pos b.pos
  p := S.ten.cyl12 _ a.p ⊓ S.ten.cyl13 _ b.p

/-- Bare cut sampled at the tensor unit. -/
def bare (x : S.pred X) : S.Sample X :=
  ⟨tUnit C, by rw [mass_unit]; exact zero_lt_one, S.ten.cyl _ x⟩

instance : Nonempty (S.Sample X) := ⟨bare ⊤⟩

/-- Replica Cauchy (including diagonal comparisons). -/
structure IsCauchy (a : ℕ → S.Sample X) : Prop where
  tendsto : Tendsto (fun n : ℕ × ℕ => (a n.1).D (a n.2)) atTop (𝓝 0)

/-- Attainment by this sequence. -/
structure Converges (a : ℕ → S.Sample X) (x : S.pred X) : Prop where
  tendsto : Tendsto (fun n => (a n).err x) atTop (𝓝 0)

variable (a b : S.Sample X)

theorem avg_nonneg : 0 ≤ a.avg := div_nonneg (S.rk_nonneg _) a.pos.le

theorem avg_le : a.avg ≤ S.mass X := by
  apply (div_le_iff₀ a.pos).mpr
  rw [← mass_tensor]
  exact S.rk_le_mass _

theorem err_nonneg (x : S.pred X) : 0 ≤ a.err x := div_nonneg dist_nonneg a.pos.le

theorem D_nonneg : 0 ≤ a.D b := div_nonneg dist_nonneg (mul_pos a.pos b.pos).le

@[simp] theorem bare_avg (x : S.pred X) : (bare x).avg = rk x := by
  dsimp only [avg, bare]
  rw [rk_cyl, mass_unit, mul_one, div_one]

@[simp] theorem bare_err (x y : S.pred X) : (bare x).err y = dist y x := by
  dsimp only [err, bare]
  rw [S.dist_cyl, mass_unit, mul_one, div_one]

end Sample

/-- The replica sequence test for attainment completeness. -/
def Sequential (S : WireSys C) : Prop :=
  ∀ ⦃X⦄ ⦃a : ℕ → S.Sample X⦄, Sample.IsCauchy a → ∃ x, Sample.Converges a x

end OAI.NumberTheory.Langlands.WireSys

end

/-!
## Estimates relating sample error and replica distance
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

namespace Sample

variable (a b : S.Sample X) (x y : S.pred X)

theorem err_le_dist_add : a.err x ≤ dist x y + a.err y := by
  apply (div_le_iff₀ a.pos).mpr
  rw [err, add_mul, div_mul_cancel₀ _ a.pos.ne', ← S.dist_cyl]
  exact dist_triangle ..

theorem dist_le_err_add : dist x y ≤ a.err x + a.err y := by
  rw [err, err, ← add_div, le_div_iff₀ a.pos, ← S.dist_cyl,
    dist_comm (S.ten.cyl _ y)]
  exact dist_triangle ..

theorem avg_sub_le : |a.avg - rk x| ≤ a.err x := by
  rw [avg, ← mul_div_cancel_right₀ (rk x) a.pos.ne', ← sub_div,
    abs_div, abs_of_pos a.pos, ← S.rk_cyl]
  apply div_le_div_of_nonneg_right _ a.pos.le
  rw [dist_comm, dist_eq_rdist]
  exact abs_rk_sub_le_rdist ..

/-- The two copies of a cylinder cut in a replica comparison coincide. -/
theorem same_point (Y Z : C) :
    S.ten.cyl12 Z (S.ten.cyl Y x) = S.ten.cyl13 Y (S.ten.cyl Z x) := by
  rw [TensorPP.cyl13, TensorPP.cyl12, TensorPP.cyl12, S.ten.cyl_assoc, S.ten.cyl_assoc,
    S.ten.cyl_iso]

theorem D_sub_err_le : |a.D b - b.err x| ≤ a.err x := by
  let u := S.ten.cyl12 b.Y a.p
  let v := S.ten.cyl13 a.Y b.p
  let w := S.ten.cyl12 b.Y (S.ten.cyl a.Y x)
  let m := S.mass a.Y * S.mass b.Y
  have hm : 0 < m := mul_pos a.pos b.pos
  have ha : a.err x = dist u w / m := by
    dsimp only [u, w, m]
    rw [dist_comm, S.dist_cyl12, mul_div_mul_right _ _ b.pos.ne']
    rfl
  have hb : b.err x = dist w v / m := by
    dsimp only [v, w, m]
    rw [same_point, S.dist_cyl13, mul_comm (S.mass a.Y), mul_div_mul_right _ _ a.pos.ne']
    rfl
  change |dist u v / m - b.err x| ≤ a.err x
  rw [ha, hb, ← sub_div, abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le ..) hm.le

theorem D_le_err_add : a.D b ≤ a.err x + b.err x :=
  sub_le_iff_le_add.mp (le_of_abs_le (a.D_sub_err_le b x))

theorem dist_le_D_add_err : dist x y ≤ a.D b + a.err x + b.err y := by
  have h := (abs_le.mp (a.D_sub_err_le b x)).1
  exact (b.dist_le_err_add x y).trans (add_le_add (by linarith) le_rfl)

@[simp] theorem bare_D : (bare x).D a = a.err x := by
  have h := (bare x).D_sub_err_le a x
  simpa only [bare_err, dist_self, abs_nonpos_iff, sub_eq_zero] using h

theorem D_eq_avg : a.D b = 2 * (a.join b).avg - a.avg - b.avg := by
  let u := S.ten.cyl12 b.Y a.p
  let v := S.ten.cyl13 a.Y b.p
  let m := S.mass a.Y * S.mass b.Y
  have ha : a.avg = rk u / m := by
    dsimp only [u, m]
    rw [S.rk_cyl12, mul_div_mul_right _ _ b.pos.ne']
    rfl
  have hb : b.avg = rk v / m := by
    dsimp only [v, m]
    rw [S.rk_cyl13, mul_comm (S.mass a.Y), mul_div_mul_right _ _ a.pos.ne']
    rfl
  have hj : (a.join b).avg = rk (u ⊔ v) / m := by
    dsimp only [avg, join]
    rw [mass_tensor]
  rw [ha, hb, hj, ← mul_div_assoc, ← sub_div, ← sub_div]
  change dist u v / m = _
  congr 1
  rw [dist_eq_rdist, rdist_eq]
  linarith [rk_sup_add_rk_inf u v]

theorem le_cyl_of_join_bare (h : ((bare x).join a).avg ≤ (bare x).avg) :
    a.p ≤ S.ten.cyl a.Y x := by
  let u := S.ten.cyl13 (tUnit C) (S.ten.cyl a.Y x)
  let v := S.ten.cyl13 (tUnit C) a.p
  dsimp only [avg, join, bare] at h
  rw [same_point, mass_tensor, S.rk_cyl, mass_unit, mul_one, div_one, one_mul,
    div_le_iff₀ a.pos] at h
  have hu : rk u = rk x * S.mass a.Y := by
    dsimp only [u]
    rw [S.rk_cyl13, S.rk_cyl, mass_unit, mul_one]
  have eq : u = u ⊔ v := eq_of_le_of_rk_ge le_sup_left (h.trans hu.ge)
  have ht : 0 < S.mass (tUnit C) := by rw [mass_unit]; exact zero_lt_one
  exact (S.cyl13_le_cyl13_iff ht _ _).mp (show v ≤ u by rw [eq]; exact le_sup_right)

end Sample
end OAI.NumberTheory.Langlands.WireSys

end

/-!
## Replica distance coherence and submodularity
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y Z : C}

-- On X-spectated cuts use the induced ordinary tensor calculus
-- (cyl12 = cyl, cyl13 = lcyl).
local notation "P" => S.toRankPP.pull (tLeft X)

variable (p : S.pred (X ⊗ₒ Y)) (q r : S.pred (X ⊗ₒ Z))

theorem replicaDist_comm :
    S.replicaDist p q = S.replicaDist q p := by
  exact TensorPP.pairDist_comm (S := P) (X := Y) (Y := Z) (S.ten.spectate X) p q

theorem replicaDist_submod :
    S.replicaDist p (q ⊔ r) + S.replicaDist p (q ⊓ r) ≤
      S.replicaDist p q + S.replicaDist p r := by
  exact TensorPP.pairDist_submod (S := P) (X := Y) (Y := Z) (S.ten.spectate X) p q r

theorem replicaDist_iso {Z' : C} (e : IsoA Z Z') :
    S.replicaDist p (S.map (X ◁ₐ e.hom) q) = S.replicaDist p q := by
  exact TensorPP.pairDist_iso (S := P) (X := Y) (S.ten.spectate X) p e q

theorem replicaDist_cyl12 (W : C) :
    S.replicaDist p (S.ten.cyl12 W q) = S.replicaDist p q * S.mass W := by
  exact TensorPP.pairDist_cyl (S := P) (X := Y) (Y := Z) (S.ten.spectate X)
    W (S.mass W) (fun _ _ => S.dist_cyl12 ..) p q

theorem replicaDist_cyl13 (W : C) :
    S.replicaDist p (S.ten.cyl13 W q) = S.replicaDist p q * S.mass W := by
  rw [TensorPP.cyl13, replicaDist_iso, replicaDist_cyl12]

end OAI.NumberTheory.Langlands.WireSys

end

/-!
## Amplifying samples and comparing replica distances
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace Sample

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y : C}
variable (a b c : S.Sample X)

theorem D_comm : a.D b = b.D a := by
  rw [D, D, replicaDist_comm, mul_comm]

@[simp] theorem D_bare (x : S.pred X) : a.D (bare x) = a.err x := by rw [D_comm, bare_D]

/-- Add a fresh spectator to the right. -/
def append (h : 0 < S.mass Y) : S.Sample X :=
  ⟨a.Y ⊗ₒ Y, by rw [mass_tensor]; exact mul_pos a.pos h, S.ten.cyl12 Y a.p⟩

/-- Add a fresh spectator to the left of existing spectator. -/
def prepend (h : 0 < S.mass Y) : S.Sample X :=
  ⟨Y ⊗ₒ a.Y, by rw [mass_tensor]; exact mul_pos h a.pos, S.ten.cyl13 Y a.p⟩

variable (h : 0 < S.mass Y)

@[simp] theorem D_append : a.D (b.append h) = a.D b := by
  dsimp only [D, append]
  rw [replicaDist_cyl12, mass_tensor, ← mul_assoc, mul_div_mul_right _ _ h.ne']

@[simp] theorem append_D : (a.append h).D b = a.D b := by rw [D_comm, D_append, D_comm]

@[simp] theorem D_prepend : a.D (b.prepend h) = a.D b := by
  dsimp only [D, prepend]
  rw [replicaDist_cyl13, mass_tensor, mul_comm (S.mass Y), ← mul_assoc,
    mul_div_mul_right _ _ h.ne']

@[simp] theorem prepend_D : (a.prepend h).D b = a.D b := by rw [D_comm, D_prepend, D_comm]

@[simp] theorem append_err (x : S.pred X) : (a.append h).err x = a.err x := by
  rw [← D_bare, append_D, D_bare]

@[simp] theorem prepend_err (x : S.pred X) : (a.prepend h).err x = a.err x := by
  rw [← D_bare, prepend_D, D_bare]

theorem D_submod : a.D (b.join c) + a.D (b.meet c) ≤ a.D b + a.D c := by
  conv_rhs => rw [← D_append a b c.pos, ← D_prepend a c b.pos]
  dsimp only [D, join, meet, append, prepend]
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (replicaDist_submod ..)
    (mul_nonneg (S.mass_nonneg _) (S.mass_nonneg _))

end Sample
end OAI.NumberTheory.Langlands.WireSys

end

/-!
## Convergence and the replica test
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

namespace Sample

theorem fst_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]; exact tendsto_fst

theorem snd_top : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]; exact tendsto_snd

theorem diag_top : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
  conv_rhs => rw [← prod_atTop_atTop_eq]
  exact tendsto_id.prodMk tendsto_id

variable {a : ℕ → S.Sample X} {x y : S.pred X}

theorem IsCauchy.diag (h : IsCauchy a) :
    Tendsto (fun n => (a n).D (a n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using h.tendsto.comp diag_top

theorem Converges.isCauchy (h : Converges a x) : IsCauchy a :=
  ⟨squeeze_zero (fun _ => D_nonneg ..) (fun _ => D_le_err_add _ _ x) (by
    simpa only [zero_add, Function.comp_def] using (h.tendsto.comp fst_top).add (h.tendsto.comp snd_top))⟩

theorem Converges.unique (hx : Converges a x) (hy : Converges a y) : x = y := by
  apply dist_eq_zero.mp
  have h := ge_of_tendsto' (hx.tendsto.add hy.tendsto) (fun n => (a n).dist_le_err_add x y)
  rw [zero_add] at h
  exact le_antisymm h dist_nonneg

theorem Converges.tendsto_avg (h : Converges a x) :
    Tendsto (fun n => (a n).avg) atTop (𝓝 (rk x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => by rw [Real.dist_eq]; exact avg_sub_le ..) h.tendsto

theorem converges_iff : Converges a x ↔ Tendsto (fun n => (a n).err x) atTop (𝓝 0) :=
  ⟨Converges.tendsto, Converges.mk⟩

theorem isCauchy_iff : IsCauchy a ↔
    Tendsto (fun n : ℕ × ℕ => (a n.1).D (a n.2)) atTop (𝓝 0) :=
  ⟨IsCauchy.tendsto, IsCauchy.mk⟩

theorem converges_bare_iff (u : ℕ → S.pred X) :
    Converges (fun n => bare (u n)) x ↔ Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [converges_iff, bare_err, dist_comm x]

theorem isCauchy_bare_iff (u : ℕ → S.pred X) :
    IsCauchy (fun n => bare (u n)) ↔ CauchySeq u := by
  simp only [isCauchy_iff, bare_D, bare_err, cauchySeq_iff_tendsto_dist_atTop_0]

theorem IsCauchy.exists_converges_of_approx [S.Complete]
    (ha : IsCauchy a) (u : ℕ → S.pred X)
    (hu : Tendsto (fun n => (a n).err (u n)) atTop (𝓝 0)) :
    ∃ x, Converges a x := by
  have h : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (a n.1).dist_le_D_add_err (a n.2) (u n.1) (u n.2)) ?_
    simpa only [zero_add, Function.comp_def] using
      (ha.tendsto.add (hu.comp fst_top)).add (hu.comp snd_top)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨x, ⟨squeeze_zero (fun _ => err_nonneg ..)
    (fun n => (a n).err_le_dist_add x (u n)) ?_⟩⟩
  rw [tendsto_iff_dist_tendsto_zero] at hx
  simpa only [zero_add, dist_comm x] using hx.add hu

theorem err_le_D_iff (a : S.Sample X) (x : S.pred X) :
    a.err x ≤ a.D a ↔
      dist (S.ten.cyl a.Y x) a.p * S.mass a.Y ≤ S.replicaDist a.p a.p := by
  rw [D, le_div_iff₀ (mul_pos a.pos a.pos), err, ← mul_assoc, div_mul_cancel₀ _ a.pos.ne']

theorem exists_err_le_D [S.Attained] (a : S.Sample X) : ∃ x, a.err x ≤ a.D a := by
  obtain ⟨x, h⟩ := S.descend a.pos a.p
  exact ⟨x, (a.err_le_D_iff x).mpr h⟩

end Sample

theorem sequential (S : WireSys C) [S.Attained] : S.Sequential := by
  intro X a h
  choose x hx using fun n => (a n).exists_err_le_D
  exact h.exists_converges_of_approx x (squeeze_zero (fun _ => Sample.err_nonneg ..) hx h.diag)

theorem Sample.IsCauchy.exists_converges [S.Attained] {a : ℕ → S.Sample X}
    (h : IsCauchy a) : ∃ x, Converges a x :=
  S.sequential h

theorem Sequential.complete (h : S.Sequential) : S.Complete where
  completeSpace X := by
    refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx⟩ := h ((Sample.isCauchy_bare_iff u).mpr hu)
    exact ⟨x, (Sample.converges_bare_iff u).mp hx⟩

end OAI.NumberTheory.Langlands.WireSys
