module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family
public import OAI.NumberTheory.Langlands.WireSys.Common

/-!
# Law of product axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

/-- The rank law of product axes. -/
structure ProductLaw (a : S.RightAct G) (f : J → S.Emb T) : Prop where
  common : S.Common T
  glb (s : Finset J) {X} (p : J → S.pred X) :
    IsGLB (Set.range fun z : J → G => rk (s.inf fun j => a.act (z j) (p j)))
      (rk (s.inf fun j => f j (p j)))

namespace ProductLaw

variable {f : J → S.Emb R} {g : J → S.Emb T}

theorem joint (hf : a.ProductLaw f) (hg : a.ProductLaw g) :
    Emb.Joint f g :=
  fun s _ _ p => (hf.glb s p).unique (hg.glb s p)

theorem extend [T.Attained] (hf : a.ProductLaw f) (hg : a.ProductLaw g)
    (h : (⨆ j, (f j).range).attain = ⊤) :
    ∃! e : R.Emb T, ∀ j, e.comp (f j) = g j :=
  (hf.common.symm.trans hg.common).extend_attain (hf.joint hg) h

theorem comp_iff (e : R.Emb T) : a.ProductLaw (fun j => e.comp (f j)) ↔ a.ProductLaw f := by
  constructor
  · intro h
    exact ⟨h.common.trans e.common.symm, fun s _ p => by
      rw [← e.rk_finset_inf_app]; exact h.glb s p⟩
  · intro h
    exact ⟨h.common.trans e.common, fun s _ p => by
      simp only [Emb.comp_app, Emb.rk_finset_inf_app]
      exact h.glb s p⟩

theorem comp (h : a.ProductLaw f) (e : R.Emb T) :
    a.ProductLaw (fun j => e.comp (f j)) :=
  (comp_iff e).mpr h

theorem twist (h : a.ProductLaw f) (z : J → G) :
    a.ProductLaw (fun j => (f j).comp (a.act (z j))) where
  common := h.common
  glb s X p := by
    let F := fun (g : J → G) => rk (s.inf fun j => a.act (g j) (p j))
    have hs : Function.Surjective (z * ·) := fun y => ⟨z⁻¹ * y, by simp⟩
    rw [← show Set.range (F ∘ (z * ·)) = Set.range F by
      simp [Set.range_comp, hs.range_eq]]
    simp only [F, Function.comp_def, Pi.mul_apply, act_mul, Emb.comp_app]
    exact h.glb s _

theorem reindex (h : a.ProductLaw f) (ι : I ↪ J) :
    a.ProductLaw (f ∘ ι) where
  common := h.common
  glb s X p := by
    let q := Function.extend ι p (fun _ => ⊥)
    have he (i) : q (ι i) = p i := ι.injective.extend_apply ..
    have H := h.glb (s.map ι) q

    simp only [Finset.inf_map, Function.comp_def, he] at H
    let F := fun (g : I → G) => rk (s.inf fun i => a.act (g i) (p i))
    have hs : Function.Surjective (fun g : J → G => g ∘ ι) := fun y =>
      ⟨Function.extend ι y 1, funext fun _ => ι.injective.extend_apply ..⟩
    rw [← show Set.range (F ∘ fun g => g ∘ ι) = Set.range F by
      simp [Set.range_comp, hs.range_eq]]
    exact H

private theorem inf_pad [DecidableEq J] [Fintype J]
    (s : Finset J) (p : J → S.pred X) (f : J → S.Emb R) :
    (Finset.univ.inf fun j => f j (if j ∈ s then p j else ⊤)) =
      (s.inf fun j => f j (p j)) := by
  apply le_antisymm
  · refine Finset.le_inf fun j hj => (Finset.inf_le (Finset.mem_univ j)).trans ?_
    simp [hj]
  · refine Finset.le_inf fun j _ => ?_
    split
    · exact Finset.inf_le ‹_›
    · simp

/-- Test only intersection across all axes. -/
theorem of_univ [Fintype J] (hc : S.Common R) (h : ∀ {X} (p : J → S.pred X),
    IsGLB (Set.range fun z : J → G => rk (Finset.univ.inf fun j => a.act (z j) (p j)))
      (rk (Finset.univ.inf fun j => f j (p j)))) :
    a.ProductLaw f where
  common := hc
  glb s X p := by
    classical
    simpa only [inf_pad] using h (fun j => if j ∈ s then p j else ⊤)

end ProductLaw

namespace Family

variable (P : a.Family) [Finite I] [Finite J]

theorem common : S.Common (P.D J) := by
  rcases isEmpty_or_nonempty J with h|⟨⟨j⟩⟩
  · let ι : J ↪ Unit := ⟨isEmptyElim, fun {i} => isEmptyElim i⟩
    exact (P.axis ()).common.trans (P.reindex ι).common.symm
  · exact (P.axis j).common

@[simp] theorem mass (X : C) : (P.D J).mass X = S.mass X :=
  (P.common.mass_eq X).symm

variable [P.Valid]

theorem law : a.ProductLaw (P.axis (J := J)) :=
  ⟨P.common, P.rank_law⟩

theorem hom_ext {e e' : (P.D J).Emb T}
    (h : ∀ (j : J) {X} (p : S.pred X), e (P.axis j p) = e' (P.axis j p)) : e = e' :=
  Emb.ext_of_generate (P.generated J) (fun j => Emb.ext (h j))

theorem extend_comp [T.Attained] {g : J → S.Emb T} (hg : a.ProductLaw g) :
    ∃! e : (P.D J).Emb T, ∀ j, e.comp (P.axis j) = g j :=
  P.law.extend hg (P.generated J)

theorem extend [T.Attained] {g : J → S.Emb T} (hg : a.ProductLaw g) :
    ∃! e : (P.D J).Emb T, ∀ (j : J) {X} (p : S.pred X), e (P.axis j p) = g j p := by
  obtain ⟨e, he, hu⟩ := P.extend_comp hg
  exact ⟨e, fun j _ p => congrArg (fun f => f p) (he j),
    fun e' h => hu e' (fun j => Emb.ext (h j))⟩

theorem range_reindex (ι : I ↪ J) :
    (P.reindex ι).range = (⨆ i : I, (P.axis (ι i)).range).attain :=
  Emb.range_of_generate (P.generated I) (fun i => Emb.ext (P.reindex_axis ι i))

theorem axis_surjective [S.Attained] [Subsingleton J] (j : J) :
    (P.axis j).Surjective := by
  rw [Emb.surjective_iff, ← P.generated J]
  have : (⨆ i : J, (P.axis i).range) = (P.axis j).range :=
    le_antisymm (iSup_le fun i => by rw [Subsingleton.elim i j])
      (le_iSup (fun i => (P.axis i).range) j)
  rw [this, Sub.attain_eq.mpr (P.axis j).attainClosed_range]

end Family
end OAI.NumberTheory.Langlands.WireSys.RightAct
