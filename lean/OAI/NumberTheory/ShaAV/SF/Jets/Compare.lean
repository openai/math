module

public import OAI.NumberTheory.ShaAV.SF.Jets.Transmit

/-!
# Path comparisons over the coefficient field

Overlaps, ordinary steps and endpoint properties in a finite table.
Ordinary steps use cleared axis tests directly, absorbing the scaling
matrices on either side. Cf. `ShaFiniteness.Jets.Sides`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC Filter

variable {u : ParamV} {K : Amb}

lemma Copy.nonzero {ι : Type} {M : Matrix ι ι K} {N : Matrix ι ι ℂ} (h : Copy M N)
    {x y} (hne : M x y ≠ 0) : N x y ≠ 0 :=
  fun he => hne (Subtype.ext ((h x y).trans he))

lemma Tag.pairwise {ι : Type} {M N P : Matrix ι ι K} {a b : ℝ} (hm : Tag M a) (hn : Tag N b)
    (h : ∀ x y, ∃ z, P x y = M x z * N z y) : Tag P (a + b) := by
  obtain ⟨f,hf,h0,ha,hm⟩ := hm
  obtain ⟨g,hg,h1,hb,hn⟩ := hn
  refine ⟨_,hf.add hg,fun w => add_nonneg (h0 w) (h1 w),?_,fun w x y => ?_⟩
  · rw [asum_add]
    exact add_le_add ha hb
  · obtain ⟨z,hz⟩ := h x y
    rw [hz, IntermediateField.coe_mul, map_mul, Real.exp_add]
    exact mul_le_mul (hm ..) (hn ..) ((w.v).nonneg _) (Real.exp_nonneg _)

namespace Raw

variable {d j k : ℕ} [NeZero d]

abbrev LeafMatV (u : ParamV) (d j k : ℕ) (R : Type) :=
  Matrix (LeafV u d j k) (LeafV u d j k) R

omit [NeZero d] in
def Edge (x y : LeafV u d j k) : Prop := x.1.1 = y.1.1 ∧ x.2 ≤ y.2

/-- A surrounding matrix over the coefficient field. -/
structure Trim (b : ℝ) (M : LeafMatV u d j k K) : Prop where
  tag : Tag M b
  unit : IsUnit M
  edge : ∀ x y, M x y ≠ 0 → Edge x y

lemma Margin.trim {M : LeafMatV u d j k ℂ} {b : ℝ} (h : Margin K M b) :
    Trim b (copy K M) :=
  let hc := copy_of_mem h.based
  ⟨h.cost.tag hc, hc.unit h.unit, fun _ _ hne => h.edge _ _ (hc.nonzero hne)⟩

namespace Trim
variable {M N : LeafMatV u d j k K} {a b : ℝ}

lemma scale_left (h : Trim a M) (g : Scaling b N) : Trim (a + b) (N * M) := by
  have e (x y) : (N * M) x y = N x x * M x y := by
    nth_rw 1 [← g.diag.diagonal_diag]
    exact Matrix.diagonal_mul ..
  rw [add_comm]
  exact ⟨g.tag.pairwise h.tag (fun x y => ⟨_,e x y⟩),
    g.unit.mul h.unit, fun x y hne => h.edge x y (right_ne_zero_of_mul ((e x y) ▸ hne))⟩

lemma scale_right (h : Trim a M) (g : Scaling b N) : Trim (a + b) (M * N) := by
  have e (x y) : (M * N) x y = M x y * N y y := by
    nth_rw 1 [← g.diag.diagonal_diag]
    exact Matrix.mul_diagonal ..
  exact ⟨h.tag.pairwise g.tag (fun x y => ⟨_,e x y⟩),
    h.unit.mul g.unit, fun x y hne => h.edge x y (left_ne_zero_of_mul ((e x y) ▸ hne))⟩

end Trim

namespace Table

variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    (T : Table A d) {z : A.Zone}

lemma overlap (hd : d = u.dF) (hz : T.Site z) (a : T.Path) :
    ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ k, ∃ M : LeafMatV u d j k K,
      Tag M (((j : ℝ) + k) * c) ∧
      (∀ x y, M x y ≠ 0 →
        Edge x y ∧ y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) ∧
      ∀ x y, (T.forward z a j k - M * T.forward z T.still j k) x y ≠ 0 →
        j + x.2.val ≤ x.1.2.2.val + y.2.val := by
  obtain ⟨c,h⟩ := T.solid.overlap hd _ hz a
  use c
  filter_upwards [T.runs,h] with j hj h k
  obtain ⟨N,hb,hc,hedge,herr⟩ := h k
  have ht := copy_of_mem hb
  refine ⟨_,hc.tag ht,fun x y ne => ?_,fun x y ne => ?_⟩
  · rcases hedge x y (ht.nonzero ne) with rfl | ⟨he,hlt,hwt⟩
    · exact ⟨⟨rfl,le_rfl⟩,le_rfl⟩
    refine ⟨⟨he,hlt.le⟩,?_⟩
    simp only [board] at hwt
    exact_mod_cast hwt
  · have e := (hj.forward_copy hz a k).sub (ht.mul (hj.forward_copy hz T.still k))
    have hwt := (herr x y (e.nonzero ne)).2
    simp only [board] at hwt
    exact_mod_cast hwt

lemma endpoint (hd : d = u.D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ bad : Finset (CoordV u d j),
      (bad.card : ℝ) ≤ ε * Fintype.card (CoordV u d j) ∧
      ∀ t x y, y ∉ bad → T.stem (T.tor t) j x y ≠ 0 →
        y.1.val = x.1.val + (A.iso t).val := by
  filter_upwards [T.runs,T.perm hd ε hε] with j hj h
  obtain ⟨bad,hb,h⟩ := h
  exact ⟨bad,hb,fun t x y hy ne => h t x y hy ((hj.stem_copy (T.site_tor t)).nonzero ne)⟩

/-- Ordinary step using a cleared formal test. -/
def Link (J : ArchKitV A) (z : A.Zone) (a b : T.Path) (e : Fin u.dim) (c : ℝ) (j : ℕ) : Prop :=
  ∀ k, ∃ L R : LeafMatV u d j k K,
    Trim (((j : ℝ) + k) * c) L ∧ Trim (((j : ℝ) + k) * c) R ∧
    ((T.forward z b j k - L * J.formal d j k e * R * T.forward z a j k).rank : ℝ)
      ≤ (1 / u.P ^ (20 * Param.A)) * Fintype.card (LeafV u d j k)

lemma walk (hd : d = u.D) {J : ArchKitV A} (hJ : Calibrated T J)
    (hz : T.Site z) (a : T.Path) :
    ∃ b : ℕ → T.Path, b 0 = T.still ∧ b (2*u.dim) = a ∧
      ∀ i < 2*u.dim, b i = b (i+1) ∨ ∃ e c,
        ∀ᶠ j in atTop, T.Link J z (b i) (b (i+1)) e c j := by
  obtain ⟨b,b0,bn,h⟩ := T.solid.walk hd _ hz a
  refine ⟨b,b0,bn,fun i hi => ?_⟩
  rcases h i hi with h|⟨e,c,h⟩
  · exact .inl h
  obtain ⟨c',hJ⟩ := hJ.formal hd
  right
  refine ⟨e,c + c',?_⟩
  filter_upwards [T.runs,h,hJ] with j hj h hJ k
  obtain ⟨L,R,hL,hR,h⟩ := h k
  obtain ⟨U,V,hU,hV,hJ⟩ := hJ k e
  rw [mul_add]
  refine ⟨_,_,hL.trim.scale_right hU,hR.trim.scale_left hV,?_⟩
  rw [mul_assoc (copy K L) U, ← mul_assoc _ V, mul_assoc (copy K L) _ V, ← hJ,
    ((hj.forward_copy hz _ _).sub ((((copy_of_mem hL.based).mul
      (hj.forward_copy T.zero _ _)).mul (copy_of_mem hR.based)).mul
        (hj.forward_copy hz _ _))).rank]
  exact h

end Table
end Raw
end OAI.NumberTheory.ShaFiniteness.Jets
