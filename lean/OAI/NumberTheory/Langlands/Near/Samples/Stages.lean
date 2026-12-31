module

public import OAI.NumberTheory.Langlands.Near.Samples.Slick
public import OAI.NumberTheory.Langlands.Near.Pulse

/-!
# Disk-stage towers satisfy approximate purity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc Function

namespace Samples

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
  {X : Type} {R : Scalars X (Cp p)}
  {H : Type} [Group H] [TopologicalSpace H]
  (S : Samples R H)

/-- All finite subfamilies come jointly from some disk. -/
def Staged : Prop :=
  ∀ {J : Type} [Finite J] (F : J → Column X H (Cp p)), (∀ i, F i ∈ S.A) →
    ∃ (q : X → D p) (T : DiskSamples p H), Surjective q ∧
      (∀ g ∈ T.A, changeBase q g ∈ S.A) ∧
      ∀ i, ∃ g ∈ T.A, changeBase q g = F i

variable {S}

lemma Staged.quotient [CompactSpace H] [IsTopologicalGroup H] (h : S.Staged)
    {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (π : H →* Q) (c : Continuous π) (s : Surjective π) :
    (S.quotient π c s).Staged := by
  intro J _ F m
  obtain ⟨q,T,o,pull,desc⟩ := h (fun i => infl π (F i)) m
  obtain ⟨u,e⟩ := o.hasRightInverse
  refine ⟨q, T.quotient π c s, o, (fun g hg => pull (infl π g) hg), ?_⟩
  intro i
  obtain ⟨g,hg,eg⟩ := desc i
  have eq : infl π (changeBase u (F i)) = g := by
    change changeBase u (infl π (F i)) = g
    rw [← eg]
    ext
    simp [e _]
  refine ⟨_, show infl π _ ∈ T.A from eq.symm ▸ hg, ?_⟩
  apply (isometry_infl s).injective
  change changeBase q (infl π (changeBase u (F i))) = _
  rw [eq,eg]

variable [Nonempty X] [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
private lemma isolateLarge {r : ℝ} (pos : 0 < r) (lt : r < 1)
    {x} (sx : S.Slick r x) (i : H) :
    ∃ f ∈ S.A, ‖f‖ ≤ 1 ∧ r ^ Fintype.card H ≤ ‖f (x,i)‖ ∧
      ∀ j, j ≠ i → f (x,j) = 0 := by
  have sep (j : H) : ∃ f ∈ S.A, ‖f‖ ≤ 1 ∧ r ≤ ‖f (x,i)‖ ∧ (j ≠ i → f (x,j) = 0) := by
    by_cases ne : i = j
    · exact ⟨1, one_mem _, by simp, by simpa using lt.le, fun h => (h ne.symm).elim⟩
    have : ¬ S.Sticky r x i j := fun t => ne (sx i j t)
    unfold Sticky at this
    push Not at this
    obtain ⟨f,m,b,g⟩ := this
    refine ⟨f - algebraMap (Cp p) _ (f (x,j)), sub_mem m (S.A.algebraMap_mem _),
      NA.sub_le b ?_, g.le, fun _ => sub_self _⟩
    rw [norm_algebraMap']; exact (f.le _).trans b
  choose f m b g z using sep
  refine ⟨∏ j, f j, S.A.prod_mem (fun _ _ => m _), tidy_prod _ _ (fun _ _ => b _), ?_, ?_⟩
  · rw [Row.prod_apply,norm_prod]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => pos.le) (fun j _ => g j)
  · intro j h
    rw [Row.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (z _ h)

open Filter Topology

variable [DiscreteTopology H] [DiskLaw]

private lemma from_slick (h : S.Staged)
    (sx : ∀ r, 0 < r → r < 1 → ∃ x, S.Slick r x) : S.Almost := by
  intro v hv
  let n := Fintype.card H
  obtain ⟨z,pos,lt,good⟩ := near_one p (P := fun t => v⁻¹ < ((t^n)^n)^2)
    (((((continuous_id.pow n).pow n).pow 2).tendsto _).eventually
      (lt_mem_nhds (by simpa using inv_lt_one_of_one_lt₀ hv)))
  obtain ⟨x,s⟩ := sx _ pos lt
  choose F fm fn big zero using isolateLarge pos lt s
  obtain ⟨q,T,o,pull,desc⟩ := h F fm
  choose G gm ge using desc
  have det : (fiber G (q x)).det = ∏ i, F i (x,i) := by
    have eq : fiber G (q x) = Matrix.diagonal (fun i => F i (x,i)) := by
      ext j i
      change changeBase q (G i) (x,j) = _
      rw [ge, Matrix.diagonal_apply]
      split
      · subst j; rfl
      · exact zero i j ‹_›
    rw [eq,Matrix.det_diagonal]
  have vol : v⁻¹ ≤ ‖volume G‖ := by
    apply le_trans _ ((volume G).le (q x))
    rw [volume_eval,det,norm_pow,norm_prod]
    refine good.le.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    simpa [n] using Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => by positivity)
      (fun i _ => big i)
  obtain ⟨d⟩ := T.duals gm (fun i => by rw [← norm_change o,ge]; exact fn _)
    (zero_lt_one.trans hv) vol
  exact ⟨⟨_,_,fun i => pull _ (d.f_mem i), fun i => pull _ (d.g_mem i), d.dual.change q,
    fun i => by rw [norm_change o]; exact d.forward _,
    fun i => by rw [norm_change o]; exact d.back _⟩⟩

lemma Staged.almost (h : S.Staged) (pg : IsPGroup p H) (roots : Roots p R (err p)) :
    S.Almost := by
  induction n : Nat.card H using Nat.strong_induction_on generalizing H with
  | h _ ih =>
    apply from_slick h
    intro r pos lt
    cases subsingleton_or_nontrivial H
    · exact ⟨Classical.ofNonempty, fun i j _ => Subsingleton.elim _ _⟩
    obtain ⟨Q, _, _, gq, small, ⟨e⟩⟩ := heart pg
    classical
    let : Fintype Q := Fintype.ofFinite _
    let : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    have card : Nat.card e.π.ker = p := by
      have eq : e.π.ker = Subgroup.zpowers e.d := by
        ext k; exact (e.ker k).trans mem_powers_iff_mem_zpowers
      rw [eq,Nat.card_zpowers,e.order]
    exact exists_slick S e.π e.surj card (ih _ (small.trans_eq n)
      (h.quotient _ continuous_of_discreteTopology _) gq rfl) roots pos lt

end Samples
end OAI.NumberTheory.Langlands.Near
