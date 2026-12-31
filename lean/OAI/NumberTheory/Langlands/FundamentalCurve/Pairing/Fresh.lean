module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI

/-!
# Using fresh parameters

A fresh clear parameter allows theta coordinates priced by a single
unit pencil with negligible error (via HeightAPI). The same parameters
give the needed flatness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k}

namespace Kit

variable (K) (b : Bunch K.G.Z n)

/-- Word algebra. -/
abbrev wordAlg (I : K.Rows) : CommAlgCat.{0} k := .of k (K.word b I)

/-- Word inclusion. -/
abbrev wordIncl (I : K.Rows) : K.wordAlg b I ⟶ K.A b :=
  CommAlgCat.ofHom (K.word b I).val

/-- Availability of fresh parameters. -/
def Fresh : Prop :=
  ∀ I, ∃ x, IsUnit x ∧ K.Bound b x 0 ∧
    FreshUnit (K.wordIncl b I) x ∧ FreshUnit (K.wordIncl b I) (x+1)

variable {K} {b : Bunch K.G.Z n}

lemma exists_word_set {s : Set (K.A b)} (hs : s.Finite) :
    ∃ I, s ⊆ K.word b I := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨I,hI⟩ := ih
    obtain ⟨J,hJ⟩ := exists_word x
    exact ⟨I ∪ J, Set.insert_subset
      (word_mono Finset.subset_union_right hJ) (hI.trans (word_mono Finset.subset_union_left))⟩

theorem Fresh.flat (h : K.Fresh b) : IsFlatRing (K.A b) := by
  intro n u hu
  rw [Ideal.eq_top_iff_one] at hu
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
  obtain ⟨I,hi⟩ := exists_word_set ((Set.finite_range u).union (Set.finite_range c))
  let u' : Fin n → K.wordAlg b I := fun i => ⟨u i, hi (.inl (Set.mem_range_self _))⟩
  let c' : Fin n → K.wordAlg b I := fun i => ⟨c i, hi (.inr (Set.mem_range_self _))⟩
  obtain ⟨x,_,_,hx,_⟩ := h I
  refine ⟨x,hx n u' ?_⟩
  rw [Ideal.eq_top_iff_one]
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨c',Subtype.ext ?_⟩
  change (K.wordIncl b I).hom (∑ i, c' i • u' i) = _
  rw [map_sum]
  exact hc

variable [Points k] [Points.AccessAPI k]

theorem word_phi (x : Phi (K.A b)) :
    ∃ I y, Phi.map (K.wordIncl b I) y = x := by
  obtain ⟨s,hs,h⟩ := Phi.finite_supp x
  obtain ⟨I,hi⟩ := exists_word_set hs
  exact ⟨I, h _ Subtype.val_injective fun x hx => ⟨⟨x,hi hx⟩,rfl⟩⟩

variable [Points.HeightAPI k]

/-- Pencil coordinate for a lift with a zero-cost error term. -/
theorem Fresh.coordinate (h : K.Fresh b) (x : Phi (K.A b)) :
    ∃ D c u v, Phi.Lift x D ∧ (0 : ℚ) < c ∧
      IsUnit u ∧ IsUnit v ∧ K.Bound b v 0 ∧
      |c • D - Trop.pair k u| ≤ Trop.pair k v := by
  obtain ⟨I,y,rfl⟩ := word_phi x
  obtain ⟨v,hv,hb,h₁,h₂⟩ := h I
  obtain ⟨d,hd,D,ht,u,h⟩ := Phi.fresh_coord h₁ h₂ y
  have hD := ht.apply
  rw [map_nsmul] at hD
  have hc : (0 : ℚ) < 2 * d ^ 2 := by positivity
  refine ⟨_,_,u,v,Phi.lift_of_term hd hD,hc,u.isUnit,hv,hb,?_⟩
  rwa [smul_inv_smul₀ hc.ne']

end Kit

namespace Panel

variable (F : Panel K b B) [Points k] [Points.AccessAPI k]

/-- Individual points are eventually fixed (the finite-word aspect of movement). -/
theorem eventually_phi (d : Deco B) (x : Phi (K.A b)) :
    ∀ᶠ r in F.folds d, Phi.map r.f x = x := by
  obtain ⟨I,y,rfl⟩ := Kit.word_phi x
  filter_upwards [F.fixes d I] with r hr
  have : K.wordIncl b I ≫ r.f = K.wordIncl b I :=
    CommAlgCat.hom_ext <| AlgHom.ext fun a => hr a.val a.property
  rw [← Phi.map_comp, this]

end Panel
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
