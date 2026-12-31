module

public import OAI.NumberTheory.Langlands.Reach
public import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.DepthFlat
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Recover
import Mathlib.Tactic.Linarith

/-!
# Bounded lattice modification

Modifying the through lattice of a wire by a condition in bounded
depth. The new lattice is free on the same wire. This also gives
depth periods (matrices with image a prescribed depth).

Here we use directly a window generator for a slightly larger width,
which automatically works at every larger width by the reach lemma;
and a finite-loss cancellation bound.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
variable {X Y Z A B : N} {s t : ℝ}

@[simp] theorem coeff_neg (f : W.Mat X Y) (d : ℝ) :
    W.coeff (-f) d = -W.coeff f d :=
  (W.win d).map_neg f

@[simp] theorem coeff_sub (f g : W.Mat X Y) (d : ℝ) :
    W.coeff (f - g) d = W.coeff f d - W.coeff g d :=
  (W.win d).map_sub f g

theorem delay_sub_iff (f g : W.Mat X Y) (d : ℝ) :
    W.Delay (f - g) d ↔ W.coeff f d = W.coeff g d := by
  rw [Delay, coeff_sub, sub_eq_zero]

theorem coeff_eq_mono {f g : W.Mat X Y} (h : s ≤ t) (e : W.coeff f t = W.coeff g t) :
    W.coeff f s = W.coeff g s := by
  rw [← res_coeff _ h, ← res_coeff _ h, e]

/-- Solvability by completeness: a non-expanding operation with a
bounded precision loss for inversion. -/
theorem solve (op : W.Mat X Y → W.Mat A B) (g : W.Mat A B) (t : ℝ) (ht : 0 ≤ t)
    (forward : ∀ f f' d, W.coeff f d = W.coeff f' d →
      W.coeff (op f) d = W.coeff (op f') d)
    (backward : ∀ f f' d, W.coeff (op f) (d+t) = W.coeff (op f') (d+t) →
      W.coeff f d = W.coeff f' d)
    (finite : ∀ d, ∃ f, W.coeff (op f) d = W.coeff g d) : ∃ f, op f = g := by
  choose k hk using finite
  refine ⟨W.mkMat (fun d => W.coeff (k (d+t)) d) ?_, W.coeff_ext (fun d => ?_)⟩
  · intro d e h
    have h' := W.coeff_eq_mono (add_le_add_left h t) (hk (d+t))
    exact (W.coeff_down _ h).trans
      (congrArg _ (backward _ _ _ (h'.trans (hk _).symm)))

  · refine (forward _ (k (d+t)) d ?_).trans (W.coeff_eq_mono (le_add_of_nonneg_right ht) (hk _))
    rfl

variable [W.Rich]

theorem column_sharp (S : Sb (W.eval t Y)) (X : N)
    (h : (len C).profile S.obj 0 ≤ W.rank X) :
    ∃ f : W.Mat X Y, (W.coeff f t).range = S := by
  obtain ⟨g,hg⟩ := W.cover_sharp _ ((W.killed_eval _ _).sub _) h
  obtain ⟨f,hf⟩ := W.lift (g ≫ₐ S.incl)
  exact ⟨f, by rw [hf, hg.range_seq, Sb.range_incl]⟩

theorem profile_window_sub (S : Sb (W.eval t Y)) (s : ℝ) :
    (len C).profile S.obj s ≤ W.rank Y := by
  have := W.depthBounded
  exact ((len C).profile_monic S.incl_monic _).trans (W.profile_eval_le ..)

theorem column (S : Sb (W.eval t Y)) :
    ∃ f : W.Mat Y Y, (W.coeff f t).range = S :=
  W.column_sharp _ _ (W.profile_window_sub ..)

/-- Factorization of a map between windows. -/
theorem factor_window (f : Mor (W.eval t X) (W.eval t Y)) (g : Mor (W.eval t Z) (W.eval t Y))
    (h : g.range ≤ f.range) : ∃ k, k ≫ₐ f = g := by
  obtain ⟨k,hk⟩ := W.projective (W.killed_eval _ _) f.factor_epic
    (g.factor ≫ₐ Sb.ofLE h)
  refine ⟨k, ?_⟩
  rw [← f.factor_incl, ← Mor.seq_assoc, hk, Mor.seq_assoc, Sb.ofLE_incl, Mor.factor_incl]

variable {W}

omit [W.Rich] in
/-- Range condition persists to all widths once reaching. -/
theorem Reaches.range_le {f : W.Mat X Y} (hf : W.Reaches f t) {g : W.Mat Z Y}
    (h : (W.coeff g t).range ≤ (W.coeff f t).range) (d : ℝ) :
    (W.coeff g d).range ≤ (W.coeff f d).range := by
  rcases le_total d t with hd|hd
  · rw [← W.push_range _ hd, ← W.push_range f hd]
    exact (W.down hd Y).push_mono h
  · rw [← hf.saturated le_rfl hd, ← Mor.push_le_iff, push_range]
    exact h

/-- Factorization solution, automatically unique by cancellation. -/
theorem Reaches.factor {f : W.Mat X Y} (hf : W.Reaches f t) (hr : W.rank X = W.rank Y)
    {g : W.Mat Z Y} (h : (W.coeff g t).range ≤ (W.coeff f t).range) :
    ∃ k : W.Mat Z X, k ≫ₐ f = g := by
  refine W.solve (fun k => k ≫ₐ f) g (max t 0) (le_max_right ..) ?_ ?_ ?_
  · intro k k' d e; rw [coeff_seq, coeff_seq, e]
  · intro k k' d e
    rw [← delay_sub_iff, ← Mor.sub_seq] at e
    exact (W.delay_sub_iff ..).mp
      ((hf.mono (le_max_left ..)).delay_left hr (le_max_right ..) e)
  · intro d
    obtain ⟨k,hk⟩ := W.factor_window _ _ (hf.range_le h d)
    obtain ⟨l,hl⟩ := W.lift k
    exact ⟨l, by rw [coeff_seq, hl, hk]⟩

variable (W)

/-- Lattice modification. -/
theorem lattice_column (S : Sb (W.eval t Y)) :
    ∃ f : W.Mat Y Y, W.Reaches f t ∧ (W.coeff f t).range = S := by
  obtain ⟨d,hd⟩ := exists_gt (max t 0)
  have h := (le_max_left t 0).trans hd.le
  obtain ⟨f,hf⟩ := W.column ((W.down h Y).pull S)
  refine ⟨f, W.reaches_of hd ?_, ?_⟩
  · rw [hf, ← down_ker _ h]
    exact (W.down h Y).ker_le_pull _
  · rw [← W.push_range _ h, hf, Mor.push_pull, (W.down_epic h Y).range, inf_top_eq]

/-- A period realizes depth t. -/
structure Period (f : W.Mat X Y) (t : ℝ) : Prop where
  rank : W.rank X = W.rank Y
  delay : W.Delay f t
  reaches : W.Reaches f t

theorem exists_period (X : N) (t : ℝ) :
    ∃ f : W.Mat X X, W.Period f t := by
  obtain ⟨f,hf,e⟩ := W.lattice_column (⊥ : Sb (W.eval t X))
  exact ⟨f, rfl, (delay_iff le_rfl).mpr (e.trans_le bot_le), hf⟩

namespace Period

variable {W} {f : W.Mat X Y}

omit [W.Rich] in
theorem range (hf : W.Period f t) (d : ℝ) :
    (W.coeff f d).range = D t (W.eval d Y) :=
  le_antisymm (hf.delay.range_le d) (hf.reaches d)

omit [W.Rich] in
theorem ker (hf : W.Period f t) (d : ℝ) :
    (W.coeff f d).ker = K t (W.eval d X) :=
  le_antisymm (hf.reaches.ker_le hf.rank d) (hf.delay.le_ker d)

theorem factor (hf : W.Period f t) {g : W.Mat Z Y} (h : W.Delay g t) :
    ∃ k : W.Mat Z X, k ≫ₐ f = g :=
  hf.reaches.factor hf.rank ((h.range_le _).trans (hf.reaches _))

omit [W.Rich] in
theorem seq {g : W.Mat Y Z} (hf : W.Period f s) (hg : W.Period g t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : W.Period (f ≫ₐ g) (s+t) :=
  ⟨hf.rank.trans hg.rank, hf.delay.seq hg.delay, hf.reaches.seq hg.reaches hs ht⟩

end Period

omit [W.Rich] in
/-- In a short exact sequence with submodule flat and quotient killed by t,
submodule maps onto the shortening by K t. -/
theorem epic_mod_K {d : ℝ} {Q : C} {u : Mor (W.eval d X) Q}
    (hu : u.Monic) (hq : Killed d Q) (h : Killed t u.range.quot) :
    (u ≫ₐ (K t Q).proj).Epic := by
  have := W.balanced
  have sh : ShortExactA u u.range.proj :=
    ⟨hu, ExactA.iff_range.mpr u.range.ker_proj.symm, u.range.proj_epic⟩
  have a := Length.h_short_flat sh hq (Or.inl (W.flat_eval ..)) t
  have b := (len C).add sh
  have c := (len C).sb_add_quot (K t Q)
  have e := (len C).ker_add_rk (u ≫ₐ (K t Q).proj)
  rw [(len C).h_killed h] at a
  rw [Length.sb_K] at c
  rw [Mor.ker_seq, Sb.ker_proj, pull_K _ hu, Length.sb_K] at e
  exact (len_faithful C).epic_of_rk (by linarith only [a,b,c,e])

omit [Measured C] in
private theorem pushout {M N' P : C} (f : Mor M N') (g : Mor M P) (h : f.ker ≤ g.ker)
    {d : ℝ} (hn : Killed d N') (hp : Killed d P) :
    ∃ (Q : C) (u : Mor P Q) (v : Mor N' Q), u.Monic ∧ f ≫ₐ v = g ≫ₐ u ∧ Killed d Q ∧
      (v ≫ₐ u.range.proj).Epic := by
  let S := (bip.lift f (-g)).range
  let u := bip.inr ≫ₐ S.proj
  let v := bip.inl ≫ₐ S.proj
  refine ⟨_, u, v, ?_, ?_, (hn.bip hp).quot S, ?_⟩
  · rw [Mor.monic_iff]
    intro p e
    have hp : bip.inr.act p ∈ S := by
      rw [← S.ker_proj, Mor.mem_ker, ← Mor.seq_apply]
      exact e
    obtain ⟨m,hm⟩ := Mor.mem_range.mp hp
    have a := congrArg bip.fst.act hm
    have b := congrArg bip.snd.act hm
    rw [← Mor.seq_apply, ← Mor.seq_apply, bip.lift_fst, bip.inr_fst, Mor.zero_apply] at a
    have z := Mor.mem_ker.mp (h (Mor.mem_ker.mpr a))
    rwa [← Mor.seq_apply, ← Mor.seq_apply, bip.lift_snd, bip.inr_snd,
      Mor.neg_apply, z, neg_zero, Mor.aid_apply, eq_comm] at b
  · have : bip.lift f (-g) ≫ₐ S.proj = 0 :=
      Mor.range_le_ker_iff.mp (le_of_eq (S.ker_proj.symm))
    rwa [bip.lift, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, Mor.neg_seq,
      ← sub_eq_add_neg, sub_eq_zero] at this
  · let p := u.range.proj
    have e : S.proj ≫ₐ p = bip.fst ≫ₐ v ≫ₐ p := by
      apply bip.ext_out
      · rw [bip.inl_fst_seq, ← Mor.seq_assoc]
      · rw [bip.inr_fst_seq, ← Mor.seq_assoc]
        exact Mor.range_le_ker_iff.mp (le_of_eq u.range.ker_proj.symm)
    have he := S.proj_epic.seq u.range.proj_epic
    rw [e] at he
    exact .of_seq he

/-- A map on the depth subobject extends. -/
theorem extend_depth {d : ℝ} {M : C} (f : Mor M (W.eval d X)) (g : Mor M (W.eval d Y))
    (hf : f.range = D t (W.eval d X)) (h : f.ker ≤ g.ker) : ∃ k, f ≫ₐ k = g := by
  obtain ⟨Q,u,v,hu,e,hq,he⟩ := pushout f g h (W.killed_eval ..) (W.killed_eval ..)
  have p : Killed t u.range.quot := by
    rw [Killed, ← push_D _ he, ← hf, ← le_bot_iff,
      Mor.push_le_iff, Mor.pull_bot, Mor.range_le_ker_iff,
      ← Mor.seq_assoc, e, Mor.seq_assoc]
    have z : u ≫ₐ u.range.proj = 0 :=
      Mor.range_le_ker_iff.mp (le_of_eq u.range.ker_proj.symm)
    rw [z, Mor.seq_zero]
  obtain ⟨k,hk⟩ := W.projective (W.killed_eval ..) (W.epic_mod_K hu hq p)
    (v ≫ₐ (K t Q).proj)
  have hz : ((k ≫ₐ u) - v).range ≤ K t Q := by
    rw [← (K t Q).ker_proj, Mor.range_le_ker_iff, Mor.sub_seq, Mor.seq_assoc, hk, sub_self]
  refine ⟨k, hu.cancel.mp ?_⟩
  rw [← e, Mor.seq_assoc, ← sub_eq_zero, ← Mor.seq_sub, ← Mor.range_le_ker_iff, hf,
    ← Mor.ker_factor]
  exact Killed.le_ker ((le_K_iff ..).mp hz) _

variable {W}

/-- Factor through the source period. This uses flatness and balanced
length; it is important in noncentral applications (could not, for example,
be inferred simply from a skew valuation with one-sided divisibility). -/
theorem Period.factor_left {f : W.Mat X Y} (hf : W.Period f t)
    {g : W.Mat X Z} (h : W.Delay g t) :
    ∃ k : W.Mat Y Z, f ≫ₐ k = g := by
  refine W.solve (fun k => f ≫ₐ k) g (max t 0) (le_max_right ..) ?_ ?_ ?_
  · intro k k' d e; rw [coeff_seq, coeff_seq, e]
  · intro k k' d e
    rw [← delay_sub_iff, ← Mor.seq_sub] at e
    exact (W.delay_sub_iff ..).mp
      ((hf.reaches.mono (le_max_left ..)).delay_right (le_max_right ..) e)
  · intro d
    obtain ⟨k,hk⟩ := W.extend_depth _ _ (hf.range d)
      ((hf.ker d).trans_le (h.le_ker d))
    obtain ⟨l,hl⟩ := W.lift k
    exact ⟨l, by rw [coeff_seq, hl, hk]⟩


/-- Cofactor on the other side too. -/
theorem Reaches.cofactor {f : W.Mat X Y} (hf : W.Reaches f t)
    (hr : W.rank X = W.rank Y) {q : W.Mat X X} (hq : W.Period q t) :
    ∃ h : W.Mat Y X, f ≫ₐ h = q := by
  obtain ⟨p,hp⟩ := W.exists_period Y t
  obtain ⟨g,hg⟩ := hf.factor hr (g := p) (by rw [hp.range]; exact hf t)
  obtain ⟨k,hk⟩ := hp.factor (g := q ≫ₐ f)
    (by rw [Delay, coeff_seq, show W.coeff q t = 0 from hq.delay, Mor.zero_seq])
  have hkg : k ≫ₐ g = q := hf.cancel_left hr (by rw [Mor.seq_assoc, hg, hk])
  obtain ⟨h,hh⟩ := hp.factor_left (g := g ≫ₐ q)
    (by rw [Delay, coeff_seq, show W.coeff q t = 0 from hq.delay, Mor.seq_zero])
  refine ⟨h, hq.reaches.cancel ?_⟩
  rw [← Mor.seq_assoc, ← hk, Mor.seq_assoc, hh, ← Mor.seq_assoc, hkg]

theorem Period.exact {f : W.Mat X Y} {g : W.Mat Y Z} (h : W.Period (f ≫ₐ g) t)
    (hr : W.rank Y = W.rank Z) : (W.coeff f t).range = (W.coeff g t).ker := by
  have hg : W.Reaches g t := by
    intro d
    refine (h.reaches d).trans ?_
    rw [coeff_seq, Mor.range_seq, ← Mor.push_top (W.coeff g d)]
    exact (W.coeff g d).push_mono le_top
  refine le_antisymm (Mor.range_le_ker_iff.mpr h.delay) ?_
  obtain ⟨a,ha⟩ := W.column (W.coeff g t).ker
  obtain ⟨k,hk⟩ := h.factor (g := a ≫ₐ g)
    (by rw [Delay, coeff_seq, ← Mor.range_le_ker_iff, ha])
  rw [← Mor.seq_assoc] at hk
  rw [← ha, ← hg.cancel_left hr hk, coeff_seq, Mor.range_seq, ← Mor.push_top (W.coeff f t)]
  exact (W.coeff f t).push_mono le_top

variable (W)

/-- Every subobject of a window is a kernel too (of a map into that window). -/
theorem row (S : Sb (W.eval t Y)) :
    ∃ f : W.Mat Y Y, (W.coeff f t).ker = S := by
  obtain ⟨f,hf,e⟩ := W.lattice_column S
  obtain ⟨p,hp⟩ := W.exists_period Y t
  obtain ⟨g,rfl⟩ := hf.cofactor rfl hp
  exact ⟨g, (hp.exact rfl).symm.trans e⟩

/-- Cogeneration with the same width and rank. -/
theorem cocover_sharp {Q : C} (X : N) (hk : Killed t Q)
    (h : (len C).profile Q 0 ≤ W.rank X) :
    ∃ f : Mor Q (W.eval t X), f.Monic := by
  obtain ⟨p,hp⟩ := W.cover_sharp X hk h
  obtain ⟨f,hf⟩ := W.row p.ker
  refine ⟨hp.desc (W.coeff f t) (le_of_eq hf.symm), Mor.monic_iff.mpr ?_⟩
  intro y e
  obtain ⟨x,rfl⟩ := hp y
  rw [← Mor.seq_apply, hp.seq_desc] at e
  exact Mor.mem_ker.mp ((le_of_eq hf) (Mor.mem_ker.mpr e))

theorem cocover_at {Q : C} (hk : Killed t Q) :
    ∃ X, ∃ f : Mor Q (W.eval t X), f.Monic := by
  have := W.depthBounded
  obtain ⟨X,p,hp⟩ := W.cover_at hk
  exact ⟨X, W.cocover_sharp X hk (((len C).profile_epic hp 0).trans (W.profile_eval_le ..))⟩

theorem cocompress {Q : C} {f : Mor Q (W.eval t X)} (hf : f.Monic)
    (Y : N) (h : (len C).profile Q 0 ≤ W.rank Y) :
    ∃ g : W.Mat X Y, (f ≫ₐ W.coeff g t).Monic := by
  have := W.depthBounded
  let e := hf.iso f.range.incl_monic f.range.range_incl.symm
  obtain ⟨g,hg⟩ := W.mds_sub X Y (fun _ => t) (fun _ => f.range)
  refine ⟨g, (len_faithful C).monic_of_rk ?_⟩
  apply (len C).eq_of_profile_eq ((W.killed_eval t Y).sub _) ((W.killed_eval t X).monic hf)
  intro s hs _
  rw [Mor.range_seq, hg 0 s, ← (len C).profile_iso e]
  exact min_eq_left (((len C).profile_anti Q hs).trans h)

theorem split_monic {Q : C} (hk : Killed t Q) {f : Mor (W.eval t X) Q} (hf : f.Monic) :
    ∃ g, f ≫ₐ g = aid (W.eval t X) := by
  obtain ⟨Y,g,hg⟩ := W.cocover_at hk
  obtain ⟨p,hp⟩ := W.cocompress (hf.seq hg) X (W.profile_eval_le ..)
  have he := (len_faithful C).epic_of_rk ((len C).rk_monic hp)
  let i := (hp.isIso he).iso
  refine ⟨g ≫ₐ W.coeff p t ≫ₐ i.inv, ?_⟩
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  exact i.hom_inv

/-- Injectivity within this width. -/
theorem injective {Q R : C} (hk : Killed t R) {i : Mor Q R} (hi : i.Monic)
    (f : Mor Q (W.eval t X)) : ∃ g, i ≫ₐ g = f := by
  obtain ⟨P,u,v,hu,e,hP,-⟩ := pushout i f (hi.ker.trans_le bot_le) hk (W.killed_eval ..)
  obtain ⟨p,hp⟩ := W.split_monic hP hu
  exact ⟨v ≫ₐ p, by rw [← Mor.seq_assoc, e, Mor.seq_assoc, hp, Mor.seq_aid]⟩

end OAI.NumberTheory.Langlands.Wires
