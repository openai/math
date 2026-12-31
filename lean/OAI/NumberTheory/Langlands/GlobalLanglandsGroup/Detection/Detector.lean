module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dictionary
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection.Recovery

/-!
# Finite-place detector (Paper 6)

The profile measures the multiplicities of pure SU(2) spins in the pairing of a
geometric parameter and a test parameter. This is the geometric input coming
from local gamma divisor comparison. We use the profile first to determine
supercuspidal matches, then to recover centered strings in general.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection

open BZ
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {W : Type} [Group W] [TopologicalSpace W]

local notation "Par" => Param (W × SU2)

def spin (X Y : Par) (h : ℕ) : ℕ :=
  ((1 : Param W).sp h * Y).homDim X

def left (X Y : Par) : ℝ → ℤ :=
  sample (fun h ↦ spin X Y h)

def profile (X Y : Par) (s : ℝ) : ℤ :=
  left X Y s - left X Y (1 - s)

/-- Basic data of local matches in ranks ≤ N, including equality of
observables (automorphic discrete derivative versus geometric profile). -/
structure Compatible (N : ℕ∞) (R : Irr K → Par → Prop) : Prop where
  rank {x X} : R x X → x.rank ≤ N
  generic {x X} : R x X → x.Generic
  unitary {x X} : R x X → X.Unitary
  dim {x X} : R x X → X.dim = x.rank
  probe (σ : UPCusp K) : σ.rank ≤ N → ∃ Y, R σ.toIrr Y
  cmp {x X} {σ : UPCusp K} {Y} : R x X → R σ.toIrr Y →
    ∀ s, gap x.support σ s = profile X Y s

variable (K) in
/-- Exact bits of Bernstein–Zelevinsky needed here. -/
structure SupportRules : Prop where
  rank (x : Irr K) : (x.support.map Letter.rank).sum = x.rank
  probe (σ : UPCusp K) : σ.toIrr.support = {σ.toLetter}
  ext {x y : Irr K} : x.Generic → y.Generic → x.support = y.support → x = y
  centered {x : Irr K} {m} : x.Generic → expand m = x.support →
    (∀ s ∈ m, s.exp = 0) → x.blocks = m
  blocksRank (x : Irr K) : (x.blocks.map Seg.rank).sum = x.rank

variable (W) in
/-- Exact bits of representation theory needed here. -/
structure SpinRules : Prop where
  test {X : Par} : X.Unitary → spin X X 0 = 1 → spin X X 2 = 0 →
    ∃ M : Param W, M.Simple ∧ M.Unitary ∧ X = M.sp 0
  zero {M L : Param W} : M.Simple → L.Simple →
    (spin (M.sp 0) (L.sp 0) 0 = 1 ↔ M = L)
  mult {M : Param W} : M.Simple → ∀ X h, spin X (M.sp 0) h = (M.sp h).mult X
  inj {M L : Param W} {h k} : M.Simple → L.Simple → M.sp h = L.sp k → M = L ∧ h = k
  sum (X : Par) : X.factors.sum = X

lemma profile_tip (X Y : Par) (h : ℕ) :
    profile X Y (tip h) = spin X Y h := by
  have hn : ¬∃ k, tip k = 1 - tip h := by
    have nt (k : ℕ) : tip k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k.cast_nonneg) zero_le_two
    rintro ⟨k, e⟩
    have : 0 < tip k := e.symm ▸ sub_pos.mpr ((nt h).trans_lt zero_lt_one)
    exact this.not_ge (nt k)
  rw [profile, left, sample_tip, sample, dite_eq_right hn, sub_zero]

omit [LocalFld K] [IsUltrametricDist K] in
lemma gap_probe_zero (σ τ : UPCusp K) :
    gap {τ.toLetter} σ (tip 0) = if σ = τ then 1 else 0 := by
  simp [gap, tip, raw, Multiset.count_singleton, UPCusp.toLetter]

omit [LocalFld K] [IsUltrametricDist K] in
lemma gap_probe_two (σ τ : UPCusp K) :
    gap {τ.toLetter} σ (tip 2) = 0 := by
  norm_num [gap, tip, raw, Multiset.count_singleton, UPCusp.toLetter]

namespace Compatible

variable {N : ℕ∞} {R : Irr K → Param (W × SU2) → Prop} (C : Compatible N R)
  (S : SupportRules K) (D : SpinRules W)

include C S

lemma detect {x y X} (hx : R x X) (hy : R y X) : x = y := by
  refine S.ext (C.generic hx) (C.generic hy) ?_
  have b {z : Irr K} (hz : R z X) {l} (hl : l ∈ z.support) : l.base.rank ≤ N := by
    have h := base_rank_le hl
    rw [S.rank] at h
    exact (Nat.cast_le.mpr h).trans (C.rank hz)
  refine gap_ext (fun σ ↦ σ.rank ≤ N) (fun _ ↦ b hx) (fun _ ↦ b hy) ?_
  intro σ hσ s
  obtain ⟨Y, hY⟩ := C.probe σ hσ
  rw [C.cmp hx hY, C.cmp hy hY]

lemma spin_zero {σ : UPCusp K} {X Y} (hx : R σ.toIrr X) (hy : R σ.toIrr Y) :
    spin X Y 0 = 1 := by
  have h := C.cmp hx hy (tip 0)
  rw [profile_tip, S.probe, gap_probe_zero, ite_eq_left rfl] at h
  exact_mod_cast h.symm

include D

lemma shape {σ : UPCusp K} {X} (hx : R σ.toIrr X) :
    ∃ M : Param W, M.Simple ∧ M.Unitary ∧ X = M.sp 0 := by
  refine D.test (C.unitary hx) (C.spin_zero S hx hx) ?_
  have h := C.cmp hx hx (tip 2)
  rw [profile_tip, S.probe, gap_probe_two] at h
  exact_mod_cast h.symm

lemma unique {σ : UPCusp K} {X Y} (hx : R σ.toIrr X) (hy : R σ.toIrr Y) :
    X = Y := by
  obtain ⟨M, hM, _, rfl⟩ := C.shape S D hx
  obtain ⟨L, hL, _, rfl⟩ := C.shape S D hy
  rw [(D.zero hM hL).mp (C.spin_zero S hx hy)]

lemma label (σ : UPCusp K) :
    ∃ M : Param W, σ.rank ≤ N → M.Simple ∧ M.Unitary ∧ R σ.toIrr (M.sp 0) := by
  by_cases hσ : σ.rank ≤ N
  · obtain ⟨Y, hY⟩ := C.probe σ hσ
    obtain ⟨M, hM, hU, rfl⟩ := C.shape S D hY
    exact ⟨M, fun _ ↦ ⟨hM, hU, hY⟩⟩
  · exact ⟨0, fun h ↦ (hσ h).elim⟩

section Package

omit D

variable {M : UPCusp K → Param W}
  (hM : ∀ σ : UPCusp K, σ.rank ≤ N →
    (M σ).Simple ∧ (M σ).Unitary ∧ R σ.toIrr ((M σ).sp 0))

include hM

omit S in
lemma label_dim {σ : UPCusp K} (hσ : σ.rank ≤ N) : (M σ).dim = σ.rank := by
  simpa only [Param.dim_sp, Nat.zero_add, mul_one] using C.dim (hM σ hσ).2.2

lemma label_inj {σ τ : UPCusp K} (hσ : σ.rank ≤ N) (hτ : τ.rank ≤ N)
    (e : M σ = M τ) : σ = τ :=
  UPCusp.ext (C.detect S (hM σ hσ).2.2 (by rw [e]; exact (hM τ hτ).2.2))

include D

omit S C [LocalFld K] [IsUltrametricDist K] in
lemma left_expected (X : Par) {σ : UPCusp K} (hσ : σ.rank ≤ N) :
    left X ((M σ).sp 0) = expected (fun τ h ↦ (M τ).sp h) X.factors σ := by
  unfold left expected
  exact congrArg sample (funext fun h ↦ by rw [D.mult (hM σ hσ).1, Param.mult_eq_count])

lemma decode {x X} (hx : R x X) :
    x.Tempered ∧ X = (x.blocks.map fun a ↦ (M a.base).sp a.ht).sum := by
  have small {r : ℕ} (hr : r ≤ x.rank) : (r : ℕ∞) ≤ N :=
    (Nat.cast_le.mpr hr).trans (C.rank hx)
  let f (τ : UPCusp K) (h : ℕ) := (M τ).sp h
  have inj : ∀ (σ τ : UPCusp K) (h k : ℕ), σ.rank ≤ x.rank → τ.rank ≤ x.rank →
      f σ h = f τ k → σ = τ ∧ h = k := by
    intro σ τ h k hσ hτ e
    obtain ⟨e₁, e₂⟩ := D.inj (hM σ (small hσ)).1 (hM τ (small hτ)).1 e
    exact ⟨C.label_inj S hM (small hσ) (small hτ) e₁, e₂⟩
  have cmp : ∀ σ : UPCusp K, σ.rank ≤ x.rank → ∀ s,
      gap x.support σ s = expected f X.factors σ s - expected f X.factors σ (1 - s) := by
    intro σ hσ s
    rw [C.cmp hx (hM σ (small hσ)).2.2, profile, left_expected D hM X (small hσ)]
  obtain ⟨m, ex, hm, le⟩ :=
    recover_segment x.rank f inj X.factors x.support (S.rank x).le cmp
  obtain rfl := (S.centered (C.generic hx) ex (fun a ha ↦ (hm a ha).1)).symm
  refine ⟨fun a ha ↦ (hm a ha).1, (Param.eq_of_le_of_dim_le ?_ ?_).symm⟩
  · obtain ⟨t, ht⟩ := exists_add_of_le le
    conv_rhs => rw [← D.sum X, ht, Multiset.sum_add]
    exact self_le_add_right _ _
  · rw [C.dim hx, Param.dim_multiset_sum, Multiset.map_map, ← S.blocksRank x]
    refine le_of_eq (congrArg Multiset.sum (Multiset.map_congr rfl (fun a ha ↦ ?_)))
    change (a.ht + 1) * a.base.rank = ((M a.base).sp a.ht).dim
    rw [Param.dim_sp, C.label_dim hM (small (hm a ha).2), mul_comm]

end Package

/-- Local dictionary theorem: recover all matched blocks and temperedness,
and distinguish matched representations. -/
theorem dictionary : ∃ M, Dictionary N R M := by
  choose M hM using C.label S D
  exact ⟨M, {
    simple := fun _ h ↦ (hM _ h).1
    unitary := fun _ h ↦ (hM _ h).2.1
    dim := fun _ ↦ C.label_dim hM
    inj := C.label_inj S hM
    single := fun h ↦ C.unique S D h (hM _ (C.rank h)).2.2
    tempered := fun h ↦ (C.decode S D hM h).1
    eval := fun h ↦ (C.decode S D hM h).2
    detect := C.detect S
  }⟩

end Compatible

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection
