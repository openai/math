module

public import OAI.NumberTheory.Langlands.Profile.Edge
public import OAI.NumberTheory.Langlands.RankedGrade

/-!
# Balance by thin increments

A profile-indexed filtration in W (antitone as the profile grows).
Given X in a second lattice Λ over W, which on all thin increments is
close to a cylinder of rank coefficient h, we obtain a rank identity on
all grades. More generally on arbitrary subobjects of W in a grade,
an upper bound for the rank of the part of X there ("balance").

Works for non-strict lengths (e.g. in specialization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open Filter

variable {W Λ : Type*} [Lattice W] [Lattice Λ] (r : Subrank W) (s : Subrank Λ)
variable (D : W → Λ) (h : ℝ) (X : Λ)

namespace Balance

def deviation (v : W) : ℝ := s (X ⊓ D v) - h * r v

local notation "d" => deviation r s D h X

theorem supermod (mono : Monotone D) (inf : ∀ u v, D (u ⊓ v) = D u ⊓ D v)
    (u v) :
    d u + d v ≤ d (u ⊔ v) + d (u ⊓ v) := by
  rw [deviation, deviation, deviation, deviation, inf, sub_add_sub_comm, sub_add_sub_comm,
    ← mul_add, ← mul_add, r.mod, ← s.mod]
  refine sub_le_sub_right (add_le_add ?_ (s.mono ?_)) _
  · exact s.mono (sup_le (inf_le_inf le_rfl (mono le_sup_left))
      (inf_le_inf le_rfl (mono le_sup_right)))
  · rw [inf_inf_inf_comm, inf_idem]

variable [IsModularLattice Λ]
variable (mono : Monotone D) (inf : ∀ u v, D (u ⊓ v) = D u ⊓ D v)

include mono in
theorem near {u v : W} {Y : Λ}
    (cyl : ∀ w, s (Y ⊓ D w) = h * r w) (w) (hw : u ≤ w) (hw' : w ≤ v) :
    |d w - d u| ≤ s.dist (grCut (D u) (D v) X) (grCut (D u) (D v) Y) := by
  have l : s.dist (grCut (D u) (D w) X) (grCut (D u) (D w) Y) ≤
      s.dist (grCut (D u) (D v) X) (grCut (D u) (D v) Y) :=
    (le_add_of_nonneg_right (s.dist_nonneg ..)).trans (s.dist_grCut_add (mono hw) (mono hw') X Y)
  have e (a b) : |s a - s b| ≤ s.dist a b :=
    abs_sub_le_iff.mpr ⟨(s.sub_le_gap ..).trans (s.gap_le_dist ..),
      (s.sub_le_gap ..).trans ((s.gap_le_dist ..).trans_eq (s.dist_comm ..))⟩
  refine le_trans ?_ ((e _ _).trans l)
  apply le_of_eq
  congr 1
  rw [deviation, deviation, ← cyl, ← cyl, sub_sub_sub_comm, ← s.grCut_sub (mono hw),
    ← s.grCut_sub (mono hw), sub_sub_sub_cancel_right]

variable {G : Type*} [Nonempty G] [TopologicalSpace G] [MeasurableSpace G]
variable {domain : Profile G → Prop} (F : Profile G → W)

include mono inf

theorem of_edge (sp : Profile.Splits domain) (anti : Antitone F)
    (small : ∀ z ε, 0 < ε → ∀ᶠ i in Profile.edge domain z,
      ∃ Y, (∀ v, s (Y ⊓ D v) = h * r v) ∧
        s.dist (grCut (D (F i.2)) (D (F i.1)) X) (grCut (D (F i.2)) (D (F i.1)) Y) ≤
          (r (F i.1) - r (F i.2)) * ε)
    {a b} (ha : domain a) (hb : domain b) (hab : a ≤ b) :
    d (F a) = d (F b) ∧ ∀ v, F b ≤ v → v ≤ F a → d v ≤ d (F b) := by
  have approx (ε : ℝ) (hε : 0 < ε) :
      d (F b) - d (F a) ≤ (r (F a) - r (F b)) * ε ∧
      ∀ v, F b ≤ v → v ≤ F a → d v - d (F b) ≤ (r (F a) - r (F b)) * ε := by
    refine sp.induction_edge (P := fun a b =>
      d (F b) - d (F a) ≤ (r (F a) - r (F b)) * ε ∧
      ∀ v, F b ≤ v → v ≤ F a → d v - d (F b) ≤ (r (F a) - r (F b)) * ε) ?_ ?_ ha hb hab
    · rintro a b c _ _ _ hab hbc ⟨k,p⟩ ⟨l,q⟩
      refine ⟨by linarith only [k,l], fun v vlo vhi => ?_⟩
      linarith only [supermod r s D h X mono inf v (F b),
        p _ le_sup_right (sup_le vhi (anti hab)), q _ (le_inf vlo (anti hbc)) inf_le_right]
    · intro z
      filter_upwards [Profile.edge_valid domain z, small z ε hε] with _ hv ht
      obtain ⟨Y,rkY,bnd⟩ := ht
      exact ⟨(abs_sub_le_iff.mp ((near r s D h X mono rkY _ (anti hv.2.2) le_rfl).trans bnd)).2,
        fun _ l u => (abs_sub_le_iff.mp ((near r s D h X mono rkY _ l u).trans bnd)).1⟩
  have cut {x y : ℝ} (hc : ∀ ε, 0 < ε → x - y ≤ (r (F a) - r (F b)) * ε) : x ≤ y := by
    apply sub_nonpos.mp
    rw [← mul_zero (r (F a) - r (F b))]
    exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono hc)
  have le (v) (l : F b ≤ v) (u : v ≤ F a) : d v ≤ d (F b) :=
    cut fun ε hε => (approx ε hε).2 v l u
  exact ⟨le_antisymm (le _ (anti hab) le_rfl) (cut fun ε hε => (approx ε hε).1), le⟩

end Balance
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
