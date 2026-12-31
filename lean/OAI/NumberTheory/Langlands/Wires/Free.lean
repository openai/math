module

public import OAI.NumberTheory.Langlands.Wires.ThroughBasic
import OAI.NumberTheory.Langlands.Length.Recover
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Free windows in rich systems

* Sharp covers
* Projectivity of free windows (among objects of matching width)
* Lifting arrows to through matrices

The key point is `compress`: a given epic arrow out of a window
remains epic after precomposing with a suitable through matrix,
provided enough rank for the target.
-/

public section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
variable {X Y : N} {A B : C} {d e : ℝ}

section

variable [W.Rich]

theorem profile_eval (d : ℝ) (X : N) (t : ℝ) :
    (len C).profile (W.eval d X) t = if max t 0 < d then W.rank X else 0 := by
  have := W.depthBounded
  exact (len C).profile_of_linear (W.h_eval d X) t

theorem profile_eval_le (d : ℝ) (X : N) (t : ℝ) :
    (len C).profile (W.eval d X) t ≤ W.rank X := by
  rw [profile_eval]
  split
  · exact le_rfl
  · exact W.rank_nonneg X

theorem cover_at (hA : Killed d A) : ∃ X, ∃ f : Mor (W.eval d X) A, f.Epic := by
  obtain ⟨e,X,f,hf⟩ := W.cover A
  refine ⟨X, ?_⟩
  rcases le_total d e with h|h
  · exact ⟨W.cutSrc h f hA, .of_seq (f := W.down h X) (by rw [down_cutSrc]; exact hf)⟩
  · exact ⟨_, (W.down_epic h X).seq hf⟩

theorem compress_quot (S : Sb (W.eval d X)) (Y : N)
    (h : (len C).profile S.quot 0 ≤ W.rank Y) :
    ∃ g : W.Mat Y X, (W.coeff g d ≫ₐ S.proj).Epic := by
  have := W.depthBounded
  obtain ⟨g,hg⟩ := W.mds_quot Y X (fun _ => d) (fun _ => S)
  have hk := (W.killed_eval d X).quot S
  refine ⟨g,(len_faithful C).epic_of_rk ?_⟩
  apply (len C).eq_of_profile_eq (hk.sub _) hk
  intro t ht _
  exact (hg 0 t).trans (min_eq_left (((len C).profile_anti _ ht).trans h))

theorem compress {f : Mor (W.eval d X) A} (hf : f.Epic)
    (Y : N) (h : (len C).profile A 0 ≤ W.rank Y) :
    ∃ g : W.Mat Y X, (W.coeff g d ≫ₐ f).Epic := by
  have := W.depthBounded
  let i := f.ker.proj_epic.iso hf f.ker.ker_proj
  obtain ⟨g,hg⟩ := W.compress_quot f.ker Y (((len C).profile_iso i 0).trans_le h)
  have he : f.ker.proj ≫ₐ i.hom = f := Mor.Epic.iso_hom ..
  have := hg.seq i.hom_epic
  rw [Mor.seq_assoc, he] at this
  exact ⟨g,this⟩

/-- Sharp free cover of a given module. -/
theorem cover_sharp (X : N) (hk : Killed d A) (h : (len C).profile A 0 ≤ W.rank X) :
    ∃ f : Mor (W.eval d X) A, f.Epic := by
  obtain ⟨Y,f,hf⟩ := W.cover_at hk
  obtain ⟨g,hg⟩ := W.compress hf X h
  exact ⟨_,hg⟩

theorem iso_eval_of_flat (X : N) (h : (len C).Flat d A)
    (hr : W.rank X = (len C).profile A 0) :
    Nonempty (IsoA (W.eval d X) A) := by
  have := W.depthBounded
  obtain ⟨f,hf⟩ := W.cover_sharp X h.killed hr.ge
  have hm : f.Monic := by
    apply (len_faithful C).monic_of_rk
    rw [(len C).rk_epic hf, len_eval, hr, h.len_eq]
  exact ⟨(hm.isIso hf).iso⟩

theorem split_epic (hk : Killed d A) {f : Mor A (W.eval d X)} (hf : f.Epic) :
    ∃ g, g ≫ₐ f = aid (W.eval d X) := by
  obtain ⟨Y,p,hp⟩ := W.cover_at hk
  obtain ⟨g,hg⟩ := W.compress (hp.seq hf) X (W.profile_eval_le ..)
  have hm := (len_faithful C).monic_of_rk ((len C).rk_epic hg)
  let i := (hm.isIso hg).iso
  refine ⟨i.inv ≫ₐ W.coeff g d ≫ₐ p, ?_⟩
  rw [Mor.seq_assoc, Mor.seq_assoc]
  exact i.inv_hom

/-- Projectivity in this width. -/
theorem projective (hk : Killed d A) {p : Mor A B} (hp : p.Epic)
    (f : Mor (W.eval d X) B) :
    ∃ g, g ≫ₐ p = f := by
  -- Pull back and split.
  let S := (bip.fst ≫ₐ f - bip.snd ≫ₐ p).ker
  have hs (z) : z ∈ S ↔ f (bip.fst.act z) = p (bip.snd.act z) := by
    unfold S
    rw [Mor.mem_ker, Mor.sub_apply, sub_eq_zero,
      Mor.seq_apply, Mor.seq_apply]
  have he : (S.incl ≫ₐ bip.fst).Epic := by
    intro x
    obtain ⟨y,hy⟩ := hp (f x)
    obtain ⟨z,hz⟩ := Sb.mem_iff.mp ((hs (bip.pair x y)).mpr (by
      rw [bip.fst_pair, bip.snd_pair, hy]))
    exact ⟨z,by rw [Mor.seq_apply, hz, bip.fst_pair]⟩
  obtain ⟨g,hg⟩ := W.split_epic (((W.killed_eval ..).bip hk).sub S) he
  have hi : S.incl ≫ₐ bip.fst ≫ₐ f = S.incl ≫ₐ bip.snd ≫ₐ p := by
    apply Mor.ext
    intro x
    simp only [Mor.seq_apply]
    exact (hs _).mp (S.incl_mem x)
  refine ⟨g ≫ₐ S.incl ≫ₐ bip.snd, ?_⟩
  rw [Mor.seq_assoc, Mor.seq_assoc, ← hi, ← Mor.seq_assoc _ _ f,
    ← Mor.seq_assoc _ _ f, hg, Mor.aid_seq]

theorem res_surjective (h : e ≤ d) (X Y : N) :
    Function.Surjective (W.res h (X := X) (Y := Y)) := by
  intro f
  obtain ⟨g,hg⟩ := W.projective (W.killed_eval d Y) (W.down_epic h Y) (W.down h X ≫ₐ f)
  exact ⟨g,(W.res_eq_iff ..).mpr hg⟩

end

/-- Assembling a matrix from a tower. -/
theorem of_tower (u : ℕ → ℝ) (hu : ∀ n, u n ≤ u (n+1)) (ht : ∀ t, ∃ n, t ≤ u n)
    (f : ∀ n, Mor (W.eval (u n) X) (W.eval (u n) Y))
    (hf : ∀ n, W.res (hu n) (f (n+1)) = f n) :
    ∃ g : W.Mat X Y, ∀ n, W.coeff g (u n) = f n := by
  have hm := monotone_nat_of_le_succ hu
  have hf' {m n} (h : m ≤ n) : W.res (hm h) (f n) = f m := by
    induction n, h using Nat.le_induction with
    | base => exact W.res_refl _
    | succ n h ih => rw [← W.res_trans (hm h) (hu n), hf, ih]
  choose n hn using ht
  let g (d) := W.res (hn d) (f (n d))
  have eg {d m} (h : d ≤ u m) : W.res h (f m) = g d := by
    rcases le_total m (n d) with e|e
    · rw [← hf' e, res_trans]
    · unfold g
      rw [← hf' e, res_trans]
  have hc : W.Compatible g := by
    intro d e h
    rw [← W.res_eq_iff]
    calc
      W.res h (g d) = _ := W.res_trans h (hn d) _
      _ = g e := eg _
  refine ⟨W.mkMat g hc, fun m => ?_⟩
  rw [coeff_mkMat, ← eg (le_refl (u m)), res_refl]

private theorem tower_lift [W.Rich] (u : ℕ → ℝ) (hu : ∀ n, u n ≤ u (n+1))
    (ht : ∀ t, ∃ n, t ≤ u n) :
    ∀ f : Mor (W.eval (u 0) X) (W.eval (u 0) Y),
      ∃ g : W.Mat X Y, W.coeff g (u 0) = f := by
  intro f
  choose k hk using fun n => W.res_surjective (hu n) X Y
  let F (n) : Mor (W.eval (u n) X) (W.eval (u n) Y) :=
    Nat.rec (motive := fun n => Mor (W.eval (u n) X) (W.eval (u n) Y)) f k n
  obtain ⟨g,hg⟩ := W.of_tower u hu ht F (fun n => hk n _)
  exact ⟨g,hg 0⟩

theorem lift [W.Rich] (f : Mor (W.eval d X) (W.eval d Y)) :
    ∃ g : W.Mat X Y, W.coeff g d = f := by
  revert f
  let u (n : ℕ) := (n : ℝ) + d
  have hu (n) : u n ≤ u (n+1) := add_le_add (Nat.cast_le.mpr n.le_succ) le_rfl
  have ht (t : ℝ) : ∃ n, t ≤ u n := by
    obtain ⟨n,h⟩ := exists_nat_gt (t - d)
    exact ⟨n, sub_le_iff_le_add.mp h.le⟩
  have e : u 0 = d := by simp only [u,Nat.cast_zero,zero_add]
  rw [← e]
  exact W.tower_lift u hu ht

theorem win_full [W.Rich] (d : ℝ) : (W.win d).Full := by
  intro X Y f
  exact W.lift (X := X) (Y := Y) f

theorem top_of_down (he : 0 < e) (h : e ≤ d) (S : Sb (W.eval d X))
    (hS : (W.down h X).push S = ⊤) : S = ⊤ := by
  have hd : D e S.quot = ⊤ := by
    apply S.proj_epic.pull_injective
    rw [← push_D e S.proj_epic, Mor.pull_push, Sb.ker_proj, ← W.down_ker h,
      sup_comm, ← Mor.pull_push, hS, Mor.pull_top, Mor.pull_top]
  have hh := (len C).sb_D_add_h S.quot e
  rw [hd, Length.sb_top, add_eq_left] at hh
  have := W.balanced
  have ht := (len C).h_chord S.quot le_rfl he.le h
  rw [Length.h_zero, zero_add, hh, sub_zero] at ht
  have hz : len C S.quot = 0 := by
    refine le_antisymm ?_ ((len C).nonneg _)
    have hv : (len C).sec S.quot 0 d ≤ 0 := nonpos_of_mul_nonpos_left ht he
    have ht := mul_nonpos_of_nonpos_of_nonneg hv (sub_nonneg.mpr (he.le.trans h))
    rwa [Length.sec_mul, Length.h_zero, sub_zero,
      (len C).h_killed ((W.killed_eval ..).quot S)] at ht
  apply (len_faithful C).sb_eq le_top
  rw [Length.sb_top]
  exact (add_zero _).symm.trans (hz ▸ (len C).sb_add_quot S)

theorem epic_res (h : e ≤ d) {f : Mor (W.eval d X) (W.eval d Y)} (hf : f.Epic) :
    (W.res h f).Epic :=
  .of_seq (f := W.down h X) (by rw [down_res]; exact hf.seq (W.down_epic _ _))

theorem epic_of_res (he : 0 < e) (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y))
    (hf : (W.res h f).Epic) : f.Epic := by
  rw [Mor.epic_iff_range]
  apply W.top_of_down he h
  rw [← Mor.range_seq, ← W.down_res h f, ((W.down_epic h X).seq hf).range]

theorem epic_all (f : W.Mat X Y) (hd : 0 < d) (hf : (W.coeff f d).Epic) (e : ℝ) :
    (W.coeff f e).Epic := by
  rcases le_total d e with h|h
  · exact W.epic_of_res hd h _ (by rwa [res_coeff])
  · rw [← W.res_coeff h]
    exact W.epic_res h hf

theorem isIso_of_coeff (f : W.Mat X Y) (hd : 0 < d)
    (hf : (W.coeff f d).IsIso) : f.IsIso := by
  have hlen := (len C).isIso hf
  rw [len_eval, len_eval, max_eq_left hd.le] at hlen
  have hr : W.rank X = W.rank Y := mul_left_cancel₀ hd.ne' hlen
  have all (t : ℝ) : (W.coeff f t).IsIso := by
    have e := W.epic_all f hd hf.epic t
    refine (Mor.Monic.isIso ?_ e)
    apply (len_faithful C).monic_of_rk
    rw [Length.rk_epic _ e, len_eval, len_eval, hr]
  choose g gl gr using all
  have c : W.Compatible g := by
    intro t s h
    apply (W.epic_all f hd hf.epic t).cancel.mp
    rw [← Mor.seq_assoc, gl, ← Mor.seq_assoc, W.coeff_down, Mor.seq_assoc, gl,
      Mor.seq_aid, Mor.aid_seq]
  exact ⟨W.mkMat g c, W.coeff_ext gl, W.coeff_ext gr⟩

theorem coeff_isIso {f : W.Mat X Y} (hf : f.IsIso) (d : ℝ) : (W.coeff f d).IsIso :=
  (W.win d).map_isIso hf

theorem iso_of_rank_eq [W.Rich] (h : W.rank X = W.rank Y) :
    Nonempty (IsoA (W.wire X) (W.wire Y)) := by
  obtain ⟨i⟩ := W.iso_eval_of_flat X (W.flat_eval 1 Y) (by
    simpa only [profile_eval, max_self, ite_eq_left zero_lt_one] using h)
  obtain ⟨f,hf⟩ := W.lift i.hom
  exact ⟨(W.isIso_of_coeff f zero_lt_one (by rw [hf]; exact i.hom_isIso)).iso⟩

end OAI.NumberTheory.Langlands.Wires
