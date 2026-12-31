module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Enlarging samples
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open ArithmeticGeometry.Langlands

open Set

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

open Polynomial in
public instance : Infinite (Ball p 0) := by
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite (Ball p 0)
  let q := Fintype.card (Ball p 0)
  have hq : 1 < q := Fintype.one_lt_card
  have hd : 0 < (X^q-X-1 : (Cp p)[X]).natDegree := by
    have h : (X^q-X : (Cp p)[X]).natDegree = q :=
      (natDegree_sub_eq_left_of_natDegree_lt (by simpa)).trans (by simp)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,h]; omega), h]
    omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp hd))
  have e : x^q = 1 + x := by
    rw [← sub_eq_iff_eq_add]
    simpa [IsRoot,sub_eq_zero] using hx
  have hm : ‖x‖ ≤ 1 := by
    by_contra! h
    have z : ‖x‖^q ≤ ‖x‖ := by
      rw [← norm_pow, e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_one.trans_le h.le) le_rfl)
    exact not_lt_of_ge z (by simpa using pow_lt_pow_right₀ h hq)
  let y : Whole p := ⟨x, hm⟩
  have z := congrArg (Ball.proj p 0) (show y^q = 1+y from Subtype.ext e)
  rw [map_pow, FiniteField.pow_card, map_add, map_one] at z
  exact one_ne_zero (add_right_cancel (z.symm.trans (zero_add _).symm))

private lemma near {x y : Whole p} (h : dist x y < pRad p n) :
    Ball.proj p n x = Ball.proj p n y := by
  rw [dist_eq_norm_sub] at h
  rcases n.eq_zero_or_pos with rfl|hn
  · exact Ball.eq_iff_zero.mpr (by simpa using h)
  · exact (Ball.eq_iff hn).mpr h.le

private lemma algLift (x : Ball p n) :
    ∃ y : Whole p, IsIntegral ℚ_[p] (y : Cp p) ∧ Ball.proj p n y = x := by
  obtain ⟨y,rfl⟩ := Ball.surj p n x
  let f := IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (Cp p)
  obtain ⟨a,ha⟩ := (Cp.denseRange p).exists_dist_lt (y : Cp p) (pRad_pos p n)
  rw [dist_comm] at ha
  have hm : ‖f a‖ ≤ 1 := by
    rw [← sub_add_cancel (f a) y]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ y.prop)
    rw [← dist_eq_norm_sub]
    exact ha.le.trans (((pRad_strictAnti p).antitone (Nat.cast_nonneg _)).trans_eq (pRad_zero p))
  exact ⟨⟨f a,hm⟩,(Algebra.IsIntegral.isIntegral a).map f, near ha⟩

private lemma ofField (F : IntermediateField ℚ_[p] (Cp p)) [FiniteDimensional ℚ_[p] F] :
    ∃ A : Sample p n, ∀ x : Whole p, (x : Cp p) ∈ F → Ball.proj p n x ∈ A := by
  have : ProperSpace F := FiniteDimensional.proper ℚ_[p] _
  let f : unitBall F →+* Whole p :=
    (F.val.toRingHom.comp (unitBall F).subtype).codRestrict _ fun x => x.prop
  let g := (Ball.proj p n).comp f
  have he : Set.Finite (range g) := by
    let : TopologicalSpace (Ball p n) := ⊥
    have : DiscreteTopology (Ball p n) := ⟨rfl⟩
    have : CompactSpace (unitBall F) := isCompact_iff_compactSpace.mp (by
      have e : (unitBall F : Set F) = Metric.closedBall 0 1 := by ext; simp
      rw [e]
      exact isCompact_closedBall ..)
    have h : Continuous g := continuous_def.mpr fun s _ =>
      Metric.isOpen_iff.mpr fun x hx => ⟨_, pRad_pos p n, fun y hy => by
        change g y ∈ s
        rw [show g y = g x from near hy]
        exact hx⟩
    exact (isCompact_range h).finite_of_discrete
  exact ⟨⟨g.range,Set.finite_coe_iff.mpr he⟩,fun x hx => ⟨⟨⟨x,hx⟩,x.prop⟩,rfl⟩⟩

namespace Sample

public section

lemma exists_cover {s : Set (Ball p n)} (hs : s.Finite) :
    ∃ A : Sample p n, ∀ x ∈ s, x ∈ A := by
  choose y hy ey using algLift (p := p) (n := n)
  let t := (fun x => (y x : Cp p)) '' s
  let F := IntermediateField.adjoin ℚ_[p] t
  have : Finite t := (hs.image _).to_subtype
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨x,-,rfl⟩; exact hy x)
  obtain ⟨A,h⟩ := ofField (n := n) F
  refine ⟨A, fun x hx => ?_⟩
  rw [← ey x]
  exact h _ (IntermediateField.subset_adjoin _ _ ⟨x,hx,rfl⟩)

lemma large (w : ℝ) {s : Set (Ball p n)} (hs : s.Finite) :
    ∃ A : Sample p n, w ≤ A.width ∧ ∀ x ∈ s, x ∈ A := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp w)
  let e := Infinite.natEmbedding (Ball p 0)
  choose y hy using fun i : Fin m => Ball.reduce_surj p (Nat.zero_le n) (e i)
  obtain ⟨A,h⟩ := exists_cover (hs.union (finite_range y))
  refine ⟨A, ?_, fun x hx => h x (.inl hx)⟩
  choose x hx using fun i => (A.mem_iff _).mp (h (y i) (.inr ⟨i,rfl⟩))
  let f : Fin m → A.residue := fun i => A.reduce _ (x i)
  have hef (i : Fin m) : A.residue.embed (f i) = e i := by simp [f,residue,hx,hy]
  have hcard := Nat.card_le_card_of_injective f (fun i j he =>
    Fin.ext (e.injective (by rw [← hef,← hef,he])))
  rw [Nat.card_fin] at hcard
  rw [← Real.log_exp w]
  exact Real.log_le_log (Real.exp_pos w) (hm.le.trans (Nat.cast_le.mpr hcard))

instance : Nonempty (Sample p n) :=
  (exists_cover finite_empty).nonempty

instance : IsDirectedOrder (Sample p n) where
  directed A B := by
    obtain ⟨C,h⟩ := exists_cover (A.finite.union B.finite)
    exact ⟨C,fun x hx => h x (.inl hx),fun x hx => h x (.inr hx)⟩

lemma exists_pre {m : ℕ} (h : m ≤ n) (A : Sample p m) :
    ∃ B : Sample p n, A ≤ B.down h := by
  obtain ⟨B,hB⟩ := exists_cover (finite_range fun x : A => Ball.proj p n (A.lift x))
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨x,rfl⟩ := (A.mem_iff _).mp hx
  obtain ⟨y,hy⟩ := (B.mem_iff _).mp (hB _ ⟨x,rfl⟩)
  exact (B.mem_down h _).mpr ⟨y,by rw [hy,Ball.reduce_proj,proj_lift]⟩

end
end Sample
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
