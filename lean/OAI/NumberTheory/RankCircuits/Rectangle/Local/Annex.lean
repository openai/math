module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

structure Pane (P : WPrism v J) where
  k : ℕ
  d : ℕ

namespace Pane

variable {P} {ι : Type} (D : P.Pane)

abbrev Subspace (P : WPrism v J) (ι : Type) := Submodule P.R (ι → P.R)
variable {X Y : Subspace P ι}

def ideal (D : P.Pane) : Ideal P.R := box ((p.val : P.R)^D.k) (P.u^D.d)


lemma p_mem : (p.val : P.R)^D.k ∈ D.ideal := box_left _ _

lemma u_mem : P.u^D.d ∈ D.ideal := box_right _ _

def floor (ι : Type) : Subspace P ι := lanes ι D.ideal

lemma into_floor {c : P.R} (h : c ∈ D.ideal) (x : ι → P.R) : c • x ∈ D.floor ι :=
  mem_lanes.mpr fun _ => D.ideal.mul_mem_right _ h

lemma rix_floor (ι : Type) [Finite ι] :
    rix (D.floor ι) ⊤ = P.q ^ (D.k*D.d*Nat.card ι) := by
  have e : lanes ι (⊤ : Ideal P.R) = ⊤ := Submodule.pi_top _
  rw [floor, ← e, rix_lanes, ideal, ← mult, P.baseBi.mult_powers, P.baseMult,
    ← pow_mul]

lemma finite [Finite ι] (h : D.floor ι ≤ X) (Y : Subspace P ι) : rix X Y ≠ 0 :=
  rix_ne_zero (by rw [D.rix_floor]; exact pow_ne_zero _ P.q_ne) h le_top


section
variable {M : Type} [AddCommGroup M] [Module P.R M] {A : Submodule P.R M} {x : M}

structure Step (A : Submodule P.R M) (x : M) : Prop where
  new : x ∉ A
  p : (p.val : P.R) • x ∈ A
  u : P.u • x ∈ A

def annex (A : Submodule P.R M) (x : M) := A ⊔ P.R ∙ x

lemma annex_le {B : Submodule P.R M} : annex A x ≤ B ↔ A ≤ B ∧ x ∈ B :=
  sup_le_iff.trans (and_congr_right' (Submodule.span_singleton_le_iff_mem ..))


lemma Step.rix_annex (h : Step A x) : rix A (annex A x) = P.q := by
  have e : IsLocalRing.maximalIdeal P.R = A.comap (LinearMap.toSpanSingleton _ _ x) := by
    apply Ideal.IsMaximal.eq_of_le (by infer_instance)
    · rw [Ideal.ne_top_iff_one]
      change (1 : P.R) • x ∉ A
      simpa using h.new
    · rw [P.maximal]
      exact box_le h.p h.u
  rw [annex, rix_sup, ← LinearMap.range_toSpanSingleton, LinearMap.range_eq_map,
    ← rix_comap, ← e, rix_top]
  rfl

lemma Step.len_annex (h : Step A x) : P.len A (annex A x) = P.μ := by
  simpa using P.len_pow (n := 1) (by rw [h.rix_annex, pow_one])

lemma rix_annex_le (hp : (p.val : P.R) • x ∈ A) (hu : P.u • x ∈ A) :
    rix A (annex A x) ≠ 0 ∧ rix A (annex A x) ≤ P.q := by
  by_cases hx : x ∈ A
  · rw [rix_of_le (annex_le.mpr ⟨le_rfl,hx⟩)]
    exact ⟨one_ne_zero,P.q_gt.le⟩
  · rw [(Step.mk hx hp hu).rix_annex]
    exact ⟨P.q_ne,le_rfl⟩

private lemma last {r : P.R} (hx : x ∉ A) {k : ℕ} (h : r^k • x ∈ A) :
    ∃ i : ℕ, r^i • x ∉ A ∧ r • (r^i • x) ∈ A := by
  induction k with
  | zero => simp [hx] at h
  | succ => rw [pow_succ', mul_smul] at h; grind
end


lemma exists_step (h : D.floor ι ≤ X) (hne : ¬Y ≤ X) :
    ∃ x ∈ Y, Step X x := by
  obtain ⟨x,y,n⟩ := Set.not_subset.mp hne
  obtain ⟨i,q,r⟩ := last n (h (D.into_floor D.p_mem _))
  obtain ⟨j,t,u⟩ := last q (h (D.into_floor D.u_mem _))
  exact ⟨_,Y.smul_mem _ (Y.smul_mem _ y),t,
    by rw [smul_comm]; exact X.smul_mem _ r,u⟩

lemma induct [Finite ι] (R : Subspace P ι → Subspace P ι → Prop)
    (base : ∀ X, D.floor ι ≤ X → R X X)
    (via : ∀ X x Y, D.floor ι ≤ X → Step X x → annex X x ≤ Y →
      R (annex X x) Y → R X Y)
    (h : D.floor ι ≤ X) (k : X ≤ Y) : R X Y := by
  induction e : rix X Y using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases f : Y ≤ X
    · rw [← k.antisymm f]; exact base _ h
    obtain ⟨x,y,s⟩ := D.exists_step h f
    have a : X ≤ annex X x := le_sup_left
    have b := annex_le.mpr ⟨k,y⟩
    apply via X x Y h s b (ih _ ?_ (h.trans a) b rfl)
    rw [← e, ← rix_mul a b, s.rix_annex]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (D.finite (h.trans a) Y)) P.q_gt


end Pane
end OAI.NumberTheory.RankCircuits.WPrism
