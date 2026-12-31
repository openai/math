module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.API
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generation deficit estimate after one edge

On raw complexes, both evaluation arrows out of the middle of an
extension are epic in degree zero. This yields generation by the
new edge rows by induction from seeds. Then apply resolution.

Cf. P4 `trees:tail`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open CategoryTheory
open scoped Ac

variable {S T : Type} {w : S → ℝ} {v : T → ℝ} {V W : Ac.{0}}
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {N : Type} {t : T}
  {e : Edge X Y G t N} {A B D : X.Act}

lemma Node.Pure.high {s : S} (h : X.Pure s A) :
    X.Q.High (-1) ((X.Γ s).obj A) :=
  h.1 (by norm_num)

variable [Abel V] [Measured V] [Abel W] [Measured W]
  {Seed : ℝ → X.Act → Prop} {d : ℕ} {c l : ℝ}

lemma Node.Basis.exact (hX : X.Basis Seed d) (s) : TriCat.Exact (X.Γ s) := by
  obtain ⟨_, h⟩ := hX.boxes
  exact h.exact s

namespace Edge

lemma Law.kills (he : e.Law Seed c) (f : A ⟶ B) {Q : W}
    {q : Mor (Y.val t (G.obj B)) Q}
    (h : ∀ n, e.beta B n ≫ₐ q = 0) (n) :
    e.beta A n ≫ₐ Y.map t (G.map f) ≫ₐ q = 0 := by
  rw [← Mor.seq_assoc, ← he.natural, Mor.seq_assoc, h, Mor.seq_zero]

lemma Law.les (he : e.Law Seed c) {f : A ⟶ B} {g : B ⟶ D} (ht : X.Act.tri f g) :
    ExactA (Y.map t (G.map f)) (Y.map t (G.map g)) :=
  he.zeroth.exact (he.exact ht)

private lemma of_high (he : e.Law Seed c) (h : Y.Q.High 0 (e.ev A)) :
    Generates (e.beta A) :=
  Generates.of_zero fun q _ => IsZeroA.eq_from (he.zeroth.of_high h) q

private lemma of_ext (hX : X.Basis Seed d) (he : e.Law Seed c)
    (ht : X.Act.ext A B D)
    (hx : X.Q.High (-1) ((X.Γ e.s).obj A))
    (hy : Y.Q.High (-1) (e.ev A))
    (ha : Generates (e.beta A)) (hd : Generates (e.beta D)) :
    Generates (e.beta B) := by
  obtain ⟨f, g, ht⟩ := ht
  have hx' : (e.F.map (X.map e.s g)).Epic :=
    he.passive.exact.map_epic (hX.zeroth.epic (hX.exact e.s ht) hx)
  have hy' : (Y.map t (G.map g)).Epic :=
    he.zeroth.epic (he.exact ht) hy
  apply Generates.of_zero
  intro Q q hq
  have kill := ha.zero (he.kills f hq)
  let k := (he.les ht).desc hy' q kill
  have hk : Y.map t (G.map g) ≫ₐ k = q :=
    (he.les ht).seq_desc hy' q kill
  have hk' : k = 0 := by
    refine hd.zero (fun n => hx'.cancel.mp ?_)
    rw [← Mor.seq_assoc, he.natural, Mor.seq_assoc, hk, hq, Mor.seq_zero]
  rw [← hk, hk', Mor.seq_zero]

private lemma of_raw (hX : X.Basis Seed d) (he : e.Law Seed c)
    (h : X.Raw Seed c A) :
    X.Q.High (-1) ((X.Γ e.s).obj A) ∧
    Y.Q.High (-1) (e.ev A) ∧
    Generates (e.beta A) := by
  induction h with
  | seed hp ha =>
    obtain ⟨pure, gen⟩ := he.positive ha hp
    have hx := hX.positive e.s ha (hp.trans_le (add_le_add le_rfl he.room))
    exact ⟨hx.high, pure.high, gen⟩
  | zero hz =>
    have hx := X.Q.high_zero (-1) ((hX.exact e.s).isZero hz)
    have hy := he.exact.isZero hz
    exact ⟨hx, Y.Q.high_zero _ hy, of_high he (Y.Q.high_zero _ hy)⟩
  | ext t _ _ ha hd =>
    exact ⟨X.Q.high_ext (t.map (hX.exact e.s)) ha.1 hd.1,
      Y.Q.high_ext (t.map he.exact) ha.2.1 hd.2.1,
      of_ext hX he t ha.1 ha.2.1 ha.2.2 hd.2.2⟩
  | susp s _ ha =>
    have hy := Y.Q.high_shift (s.map he.exact) ha.2.1 (show (0:ℝ) ≤ -1+1 by norm_num)
    exact ⟨X.Q.high_shift (s.map (hX.exact e.s)) ha.1 (by norm_num),
      Y.Q.high_mono hy (by norm_num), of_high he hy⟩

private lemma defect (he : e.Law Seed c) (ht : X.Act.ext A B D)
    (ha : Generates (e.beta A)) {ε} (hd : Y.Q.J 0 (e.ev D) ≤ ε) :
    Defect (e.beta B) ε := by
  obtain ⟨f, g, ht⟩ := ht
  intro Q q hq
  have kill := ha.zero (he.kills f hq)
  calc
    (len W).rk q ≤ (len W).rk (Y.map t (G.map g)) := by
      apply (len W).rk_le_of_ker_le
      rw [← (he.les ht).range]
      exact Mor.range_le_ker_iff.mpr kill
    _ ≤ len W (Y.val t (G.obj D)) := (len W).rk_le_tgt _
    _ ≤ Y.Q.J 0 (e.ev D) := he.zeroth.length_le_J _
    _ ≤ _ := hd

private lemma of_resolved (hX : X.Basis Seed d) (he : e.Law Seed c)
    (h : e.Resolved Seed c A) : Generates (e.beta A) := by
  apply generates_iff_defect.mpr
  intro Q q hq
  apply le_of_forall_pos_le_add
  intro ε hp
  rw [zero_add]
  obtain ⟨_, _, ht, hr, hd⟩ := h ε hp
  exact defect he ht (of_raw hX he hr).2.2 hd q hq

theorem tail (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c) :
    e.Tail l := by
  obtain ⟨C, s, hp, hs, h⟩ := lower_resolution hX he hc
  refine ⟨C, s, hp, hs, ?_⟩
  intro A f hf hA
  obtain ⟨bound, H, K, ht, hr, hd⟩ := h A hf hA
  exact ⟨bound, defect he ht (of_resolved hX he hr) ((Y.Q.J_le_mass _ _).trans hd)⟩

lemma beta_generates (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    (hA : ∀ s, l < w s → X.Pure s A) :
    Generates (e.beta A) := by
  obtain ⟨C, s, _, hs, h⟩ := tail hX he hc
  have test q hq := hX.zeroth.integral.J_one_eq_zero_iff.mpr (hA q (hs q hq)).1
  apply generates_iff_defect.mpr
  intro Q q hq
  exact ((h A le_rfl (fun q hq => (test q hq).le)).2 q hq).trans (mul_zero C).le

end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Tree
