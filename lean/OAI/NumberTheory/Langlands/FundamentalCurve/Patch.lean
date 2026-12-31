module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Patch.Band
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Patch for compact orbit uniqueness

We use these fixed profiles:

* `a` and a moving high-time `b n` are the braid pair.
* `s c` is a short packet; `x` a packet consisting of two such components,
  with mass **more than half** that of `b n`.
* In an O13-style chain, use near-zero `e`, high `p n`, and shifted
  `q (n+c)` (for the two-component packet).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Patch

open Profile TimeGroup

variable (G : Type) [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def a : Profile G :=
  (exists_band G 0 0.00005 0.0001 1 (by norm_num) (by norm_num)).choose

lemma a_band : Band (a G) 0 0.00005 0.0001 1 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

def b (n : ℝ) : Profile G :=
  (exists_band G n 0.0099 0.01 100 (by norm_num) (by norm_num)).choose

lemma b_band (n : ℝ) : Band (b G n) n 0.0099 0.01 100 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

def e : Profile G :=
  (exists_band G 0 0.0062 0.0063 96 (by norm_num) (by norm_num)).choose

lemma e_band : Band (e G) 0 0.0062 0.0063 96 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

def p (n : ℝ) : Profile G :=
  (exists_band G n 0.0064 0.0065 97 (by norm_num) (by norm_num)).choose

lemma p_band (n : ℝ) : Band (p G n) n 0.0064 0.0065 97 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

def q (n : ℝ) : Profile G :=
  (exists_band G n 0.0066 0.0067 98 (by norm_num) (by norm_num)).choose

lemma q_band (n : ℝ) : Band (q G n) n 0.0066 0.0067 98 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

def s (c : ℝ) : Profile G :=
  (exists_band G c 0.00295 0.003 94 (by norm_num) (by norm_num)).choose

lemma s_band (c : ℝ) : Band (s G c) c 0.00295 0.003 94 :=
  (exists_band G _ _ _ _ (by norm_num) (by norm_num)).choose_spec

@[expose] def x := s G (-0.0031) + s G 0.0031

lemma s_disjoint :
    Disjoint (tsupport (s G (-0.0031))) (tsupport (s G 0.0031)) :=
  (s_band G _).disjoint (s_band G _).toBox (by norm_num)

lemma x_box : Box (x G) 0 0.0061 94 := by
  exact Box.add ((s_band G _).mono (by norm_num) le_rfl)
    ((s_band G _).mono (by norm_num) le_rfl) (s_disjoint G)

lemma ab_disjoint {n : ℝ} (hn : 100 ≤ n) :
    Disjoint (tsupport (a G)) (tsupport (b G n)) :=
  (a_band G).disjoint (b_band G n).toBox (by linarith)

variable [Group G] [IsTopologicalGroup G]

variable {G} in
structure Good (F : Profile G) : Prop where
  step : ∀ [DiscreteTopology G] [Subsingleton G], F.OpenStep
  pos : 0 < F.mass
  lt : F.mass < 3

variable {G} in
private lemma good {F : Profile G} {d l r h : ℝ} (H : Band F d l r h)
    (hs : 0 ≤ l ∧ 0 ≤ r ∧ 0 < 2*l*h ∧ 2*r*h < 3) : Good F :=
  ⟨H.step, hs.2.2.1.trans_le (H.le_mass hs.1), (H.mass_le hs.2.1).trans_lt hs.2.2.2⟩

lemma a_good : Good (a G) := good (a_band G) (by norm_num)

lemma b_good (n : ℝ) : Good (b G n) := good (b_band G n) (by norm_num)

lemma e_good : Good (e G) := good (e_band G) (by norm_num)

lemma p_good (n : ℝ) : Good (p G n) := good (p_band G n) (by norm_num)

lemma q_good (n : ℝ) : Good (q G n) := good (q_band G n) (by norm_num)

lemma s_good (c : ℝ) : Good (s G c) := good (s_band G c) (by norm_num)

lemma s_mass (c) : 0.55 < (s G c).mass :=
  lt_of_lt_of_le (by norm_num) ((s_band G c).le_mass (by norm_num))

lemma x_mass : 1.1 < (x G).mass := by
  rw [x, Profile.mass_add]; linarith [s_mass G (-0.0031), s_mass G 0.0031]

lemma x_good : Good (x G) where
  step := by
    intro _ _
    have eq : x G = s G (-0.0031) ⊔ s G 0.0031 := by
      ext z
      rw [x, Profile.add_apply, Profile.sup_apply]
      by_cases hz : z ∈ tsupport (s G (-0.0031))
      · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (s_disjoint G) hz), add_zero]
        exact (sup_of_le_left ((s G _).nonneg _)).symm
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_add]
        exact (sup_of_le_right ((s G _).nonneg _)).symm
    rw [eq]
    exact .sup (s_band G _).step (s_band G _).step
  pos := lt_trans (by norm_num) (x_mass G)
  lt := ((x_box G).mass_le (by norm_num)).trans_lt (by norm_num)

variable {G} in
omit [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G] in
private lemma covers {A B C : Profile G} {c d r s h i l w k m : ℝ}
    (u : Band C m l w k) (a : Box A c r h) (b : Box B d s i)
    (hm : c+d=m) (hl : r+s ≤ l)
    (hi : i < (k-h)*(c-r+1)) (hk : h ≤ k) :
    C.Covers (grow A.shadow B.shadow) :=
  (hm ▸ u : Band C (c+d) l w k).covers a b hl
    (hi.trans_le (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sub_nonneg.mpr hk)))

omit [IsTopologicalGroup G] in
lemma e_covers {X : Profile G} (hX : Box X 0 0.0061 94) :
    (e G).Covers (grow (a G).shadow X.shadow) := by
  apply covers (e_band G) (a_band G).toBox hX <;> norm_num

omit [IsTopologicalGroup G] in
lemma p_covers {U : Profile G} {n} (hu : Box U n 0.0001 0.5) :
    (p G n).Covers (grow (e G).shadow U.shadow) := by
  apply covers (p_band G n) (e_band G).toBox hu <;> norm_num

omit [IsTopologicalGroup G] in
lemma q_covers {U : Profile G} {c h n : ℝ} (hu : Box U c 0.0001 h) (hn : h ≤ n) :
    (q G (n+c)).Covers (grow (p G n).shadow U.shadow) := by
  apply covers (q_band G _) (p_band G n).toBox hu rfl (by norm_num) (by linarith) (by norm_num)

private lemma s_adj {c} (hc : c ≤ 0.0031) : Box (s G c).adjoint (-c) 0.003 100 := by
  apply (s_band G c).adjoint
  have he := Real.add_one_le_exp (-(c+0.003))
  rw [Real.exp_neg] at he
  have : (0.99 : ℝ) ≤ (Real.exp (c+0.003))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at this
  linarith

lemma b_covers_p {n : ℝ} (hn : 100 ≤ n) :
    (b G n).Covers (grow (p G n).shadow (s G 0).adjoint.shadow) := by
  apply covers (b_band G n) (p_band G n).toBox (s_adj G (by norm_num)) <;> linarith

lemma b_covers_q {n c : ℝ} (hn : 100 ≤ n) (hc : |c| ≤ 0.0031) :
    (b G n).Covers (grow (q G (n+c)).shadow (s G c).adjoint.shadow) := by
  rw [abs_le] at hc
  apply covers (b_band G n) (q_band G _).toBox (s_adj G hc.2) <;> linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Patch
