module

public import OAI.NumberTheory.Langlands.SeedTransport
public import OAI.NumberTheory.Langlands.Law.Disp
public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps
import OAI.NumberTheory.Langlands.ArrayBlocks

/-!
# Motion of array flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

variable {C : Ac} [Abel C] [Measured C] [QLinear C] {n : ℕ} {P : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]
  (F : NFlag n (Sb (copies I P)))

def motion (u : MatIso I I) : ℝ := F.disp (u.iso P)

theorem motion_nonneg (u : MatIso I I) : 0 ≤ F.motion u := F.disp_nonneg _

theorem motion_symm (u : MatIso I I) : F.motion u.symm = F.motion u := by
  rw [motion, MatIso.iso_symm, disp_symm, motion]

theorem motion_trans (u v : MatIso I I) :
    F.motion (u.trans v) ≤ F.motion u + F.motion v := by
  rw [motion, MatIso.iso_trans]
  exact F.disp_trans ..

theorem motion_le (u : MatIso I I) (k : ℕ)
    (h : F.MatLoss u.mat k) (h' : F.MatLoss u.symm.mat k) :
    F.motion u ≤ k :=
  F.disp_le _ k h h'

def permDisp : Law.Disp I where
  d e := F.motion (.ofEquiv e)
  nonneg e := F.motion_nonneg _
  symm e := by rw [MatIso.ofEquiv_symm, motion_symm]
  tri e f := by rw [MatIso.ofEquiv_trans]; exact F.motion_trans _ _
  quad e f he _ h := by
    rw [MatIso.ofEquiv_trans, motion, MatIso.iso_trans]
    exact F.disp_quad _ _
      (by rw [← MatIso.iso_symm, ← MatIso.ofEquiv_symm, he])
      (by simp only [← MatIso.iso_trans, ← MatIso.ofEquiv_trans, h])

theorem motion_conj (u v w : MatIso I I) (h : u.trans v = w.trans u) :
    F.motion v ≤ F.motion w + 2 * F.motion u := by
  have hv := F.motion_trans u.symm (w.trans u)
  rw [motion_symm, show u.symm.trans (w.trans u) = v by
    rw [← h, ← MatIso.trans_assoc, MatIso.symm_trans_cancel, MatIso.refl_trans]] at hv
  linarith only [hv, F.motion_trans w u]

theorem switchRms_eq :
    F.switchRms = (F.replicate I).motion (.ofEquiv (Equiv.prodComm I I)) := by
  rw [motion, MatIso.iso_ofEquiv]
  rfl

@[simp] theorem motion_refl : F.motion (.refl I) = 0 := by
  unfold motion disp
  apply le_antisymm _ (rms_nonneg ..)
  rw [MatIso.iso_refl]
  exact_mod_cast F.disp_le (.refl _) 0 (F.loss_id 0) (F.loss_id 0)

theorem motion_conj' (u v w : MatIso I I) (h : v.trans u = u.trans w) :
    F.motion v ≤ F.motion w + 2 * F.motion u := by
  have hv := F.motion_trans (u.trans w) u.symm
  rw [motion_symm, show (u.trans w).trans u.symm = v by
    rw [← h, MatIso.trans_assoc, MatIso.trans_symm_cancel, MatIso.trans_refl]] at hv
  linarith only [hv, F.motion_trans u w]

theorem motion_kronecker [Nonempty J] (u : MatIso J J) (v : MatIso I I) :
    (F.replicate J).motion (u.kronecker v) = F.motion v := by
  have he : ((F.replicate J).along ((u.kronecker v).iso P)) =
      (F.along (v.iso P)).replicate J := by
    ext k : 1
    exact MatIso.kronecker_onCut_replicate u v (F.ge k)
  rw [motion, disp, he]
  apply (F.pairScale_tile (F.along _) (Equiv.refl _)).rms
  exact_mod_cast Nat.card_pos

private theorem ofEquiv_prod (e : Equiv.Perm J) (f : Equiv.Perm I) :
    MatIso.ofEquiv (e.prodCongr f) = (MatIso.ofEquiv e).kronecker (.ofEquiv f) := by
  classical
  apply MatIso.ext
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [MatIso.mat_ofEquiv_apply, ite_and]
  split_ifs <;> rfl

theorem motion_prod [Nonempty J] (e : Equiv.Perm J) (f : Equiv.Perm I) :
    (F.replicate J).motion (.ofEquiv (e.prodCongr f)) = F.motion (.ofEquiv f) := by
  rw [ofEquiv_prod, motion_kronecker]

omit [QLinear C] in
theorem cost_direct {ι : Type*} [Fintype ι] {X : ι → C}
    (G H : ∀ i, NFlag n (Sb (X i))) :
    (direct G).cost (direct H) = ∑ i, (G i).cost (H i) := by
  have eqn (G H : ∀ i, NFlag n (Sb (X i))) :
      (direct G).dot (direct H) = ∑ i, (G i).dot (H i) := by
    simp only [dot, slice, ge_direct, ← Sb.prodPi_inf, mass_sb, Length.sb_prodPi]
    rw [Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [cost, energy, eqn, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

omit [QLinear C] in
theorem rms_direct_le {ι : Type*} [Finite ι]
    (G H : ι → NFlag n (Sb P)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, (G i).rms (H i) ≤ r) :
    (direct G).rms (direct H) ≤ r := by
  let := Fintype.ofFinite ι
  rw [← sq_le_sq₀ (rms_nonneg ..) hr, rms_sq, cost_direct, Length.apply_bipro]
  have hp := (len C).nonneg P
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, sq_nonneg]
  cases isEmpty_or_nonempty ι
  · simp [sq_nonneg]
  apply (div_le_iff₀ (Finset.sum_pos (fun _ _ => hp) Finset.univ_nonempty)).mpr
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (div_le_iff₀ hp).mp
    (by rw [← rms_sq]; exact pow_le_pow_left₀ (rms_nonneg ..) (h i) _)

theorem motion_blocks_le (u : J → MatIso I I) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, F.motion (u j) ≤ r) :
    (F.replicate J).motion (.blocksProd u) ≤ r := by
  have he : ((F.replicate J).along ((MatIso.blocksProd u).iso P)) =
      (direct (fun j => F.along ((u j).iso P))).along (copies.packProd P (Equiv.refl _)) := by
    ext k : 1
    exact MatIso.blocksProd_onCut_packProd u (fun _ => F.ge k) (Equiv.refl _) (Equiv.refl _)
  rw [motion, disp, he, replicate, tile, rms_along]
  exact rms_direct_le _ _ hr h


open Real Law

/-- Switch bound via dyadic blocks. -/
theorem switchRms_blocks {ι α : Type*} [Fintype ι] [Finite α] [Nonempty α] {b : ℕ}
    (G : NFlag n (Sb (copies (ι → α) P))) (d : Blocks ι b)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j < b, G.motion (.ofEquiv (Word.perm α (d.step j))) ≤ r * (j+1)) :
    G.switchRms ≤ √(2 ^ b) *
      ((G.replicate (ι → α)).motion (.ofEquiv (Word.flip α {d.start})) + 32 * r) := by
  rw [switchRms_eq]
  refine (G.replicate (ι → α)).permDisp.exchange_le d hr ?_
  intro j hj
  dsimp only [permDisp]
  rw [motion_prod]
  exact h j hj

end OAI.NumberTheory.Langlands.NFlag
