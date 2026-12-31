module

public import OAI.NumberTheory.Langlands.Price.SRC

/-!
# Transport and reflection of profile convergence and SRC

The first section gives the API for strict functors; the second gives
the same for enhanced functors (kept separate as the postcomposition
syntaxes are not definitionally equal).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {C D : DGCat.{0}} [Stable C] [Stable D]
variable {P : Price C.triCat} {Q : Price D.triCat}
variable {X Y : Diag seq C} {f : X ⟶ Y}

private lemma finiteProfile_fields : P.FiniteProfile X ↔
    (∀ p, ∃ v, P.Cap X p v) ∧ (∃ a b, ∀ p ∉ Set.Icc a b, P.Cap X p 0) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

private lemma strongSeq_fields : P.StrongSeq X ↔
    (∀ p ε, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ ⦃j⦄ (h : i ≤ j), P.rcost p (X.go h) < ε) ∧
    (∃ a b, ∀ p ∉ Set.Icc a b, Tendsto (fun i : ℕ => P.r p (X.ob i)) atTop (𝓝 0)) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

section

variable {F : DG.Strict C D}

lemma NullProfile.post (h : P.NullProfile X) (hf : P.MapBounded Q F.h) : Q.NullProfile ((F.post seq).obj X) := by
  refine h.preserved F.h hf (F.post seq).h (F.post seq).exact (fun _ _ => ⟨Iso.refl _⟩) ?_
  intro Y hy i
  obtain ⟨j,d,k⟩ := hy i
  exact ⟨j,d,show ((F.post seq).obj Y).go d = 0 from by rw [F.post_go,k,F.h.map_zero]⟩

lemma ProfileConv.post (h : P.ProfileConv f) (hf : P.MapBounded Q F.h) :
    Q.ProfileConv ((F.post seq).h.map f) :=
  (profileConv_iff ((F.post seq).exact ((seq ⤇ C).triCat.coneObj_tri f).choose_spec)).mpr
    ⟨h.isConst.post F,h.null.post hf⟩

lemma SRC.post (h : P.SRC f) (hf : P.MapBounded Q F.h) : Q.SRC ((F.post seq).h.map f) := by
  refine ⟨h.isConst.post F,fun p => ?_⟩
  simp only [atV_post]
  exact h.error.map F.exact hf p

lemma FiniteProfile.post (h : P.FiniteProfile X) (dc : P.DirectComplete)
    (hf : P.MapBounded Q F.h) : Q.FiniteProfile ((F.post seq).obj X) := by
  obtain ⟨_,_,k⟩ := h.exists_conv dc
  exact (k.post hf).finite

lemma StrongSeq.post (h : P.StrongSeq X) (dc : P.DirectComplete)
    (hf : P.MapBounded Q F.h) : Q.StrongSeq ((F.post seq).obj X) := by
  obtain ⟨_,_,k⟩ := h.exists_src dc
  exact (k.post hf).strong

variable (hf : P.Display Q F.h)
include hf

lemma Display.cap_post {p v : ℝ} : Q.Cap ((F.post seq).obj X) p v ↔ P.Cap X p v := by
  simp only [Cap,F.post_go,hf.rk]

lemma Display.nullProfile_post : Q.NullProfile ((F.post seq).obj X) ↔ P.NullProfile X :=
  forall_congr' fun _ => hf.cap_post

lemma Display.finiteProfile_post : Q.FiniteProfile ((F.post seq).obj X) ↔ P.FiniteProfile X := by
  rw [finiteProfile_fields,finiteProfile_fields]
  simp only [hf.cap_post]

lemma Display.strongSeq_post : Q.StrongSeq ((F.post seq).obj X) ↔ P.StrongSeq X := by
  rw [strongSeq_fields,strongSeq_fields]
  simp only [F.post_go,hf.rcost,← hf.r]
  rfl

lemma Display.const_post : seq.IsConst ((F.post seq).obj X) ↔ seq.IsConst X := by
  refine ⟨fun h i => ?_,fun h => h.post F⟩
  have k := h i
  rw [F.post_step,← Q.cost_eq_zero_iff,hf.cost,P.cost_eq_zero_iff] at k
  exact k

lemma Display.profileConv_post :
    Q.ProfileConv ((F.post seq).h.map f) ↔ P.ProfileConv f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ C).triCat.cone f
  rw [profileConv_iff ((F.post seq).exact t), profileConv_iff t]
  exact and_congr hf.const_post hf.nullProfile_post

lemma Display.src_post : Q.SRC ((F.post seq).h.map f) ↔ P.SRC f := by
  refine ⟨fun h => ⟨hf.const_post.mp h.isConst,fun p => ?_⟩,
    fun h => h.post hf.mapBounded⟩
  simpa only [atV_post,hf.rcost] using h.error p

end

section

variable {F : Enh C D}

lemma NullProfile.comp (h : P.NullProfile X) (hf : P.MapBounded Q F.h) : Q.NullProfile (F.comp X) := by
  refine h.preserved F.h hf (F.post seq).h (F.post seq).exact (fun _ _ => ⟨Iso.refl _⟩) ?_
  intro Y hy i
  obtain ⟨j,d,k⟩ := hy i
  exact ⟨j,d,show (F.comp Y).go d = 0 from by rw [F.comp_go,k,F.h.map_zero]⟩

lemma ProfileConv.comp (h : P.ProfileConv f) (hf : P.MapBounded Q F.h) :
    Q.ProfileConv ((F.post seq).h.map f) :=
  (profileConv_iff ((F.post seq).exact ((seq ⤇ C).triCat.coneObj_tri f).choose_spec)).mpr
    ⟨h.isConst.comp F,h.null.comp hf⟩

lemma SRC.comp (h : P.SRC f) (hf : P.MapBounded Q F.h) : Q.SRC ((F.post seq).h.map f) := by
  refine ⟨h.isConst.comp F,fun p => ?_⟩
  simp only [atV_post_enh]
  exact h.error.map F.exact hf p

lemma FiniteProfile.comp (h : P.FiniteProfile X) (dc : P.DirectComplete)
    (hf : P.MapBounded Q F.h) : Q.FiniteProfile (F.comp X) := by
  obtain ⟨_,_,k⟩ := h.exists_conv dc
  exact (k.comp hf).finite

lemma StrongSeq.comp (h : P.StrongSeq X) (dc : P.DirectComplete)
    (hf : P.MapBounded Q F.h) : Q.StrongSeq (F.comp X) := by
  obtain ⟨_,_,k⟩ := h.exists_src dc
  exact (k.comp hf).strong

variable (hf : P.Display Q F.h)
include hf

lemma Display.cap_comp {p v : ℝ} : Q.Cap (F.comp X) p v ↔ P.Cap X p v := by
  simp only [Cap,F.comp_go,hf.rk]

lemma Display.nullProfile_comp : Q.NullProfile (F.comp X) ↔ P.NullProfile X :=
  forall_congr' fun _ => hf.cap_comp

lemma Display.finiteProfile_comp : Q.FiniteProfile (F.comp X) ↔ P.FiniteProfile X := by
  rw [finiteProfile_fields,finiteProfile_fields]
  simp only [hf.cap_comp]

lemma Display.strongSeq_comp : Q.StrongSeq (F.comp X) ↔ P.StrongSeq X := by
  rw [strongSeq_fields,strongSeq_fields]
  simp only [F.comp_go,hf.rcost,← hf.r]
  rfl

lemma Display.const_comp : seq.IsConst (F.comp X) ↔ seq.IsConst X := by
  refine ⟨fun h i => ?_,fun h => h.comp F⟩
  have k := h i
  rw [F.comp_step,← Q.cost_eq_zero_iff,hf.cost,P.cost_eq_zero_iff] at k
  exact k

lemma Display.profileConv_comp :
    Q.ProfileConv ((F.post seq).h.map f) ↔ P.ProfileConv f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ C).triCat.cone f
  rw [profileConv_iff ((F.post seq).exact t), profileConv_iff t]
  exact and_congr hf.const_comp hf.nullProfile_comp

lemma Display.src_comp : Q.SRC ((F.post seq).h.map f) ↔ P.SRC f := by
  refine ⟨fun h => ⟨hf.const_comp.mp h.isConst,fun p => ?_⟩,
    fun h => h.comp hf.mapBounded⟩
  simpa only [atV_post_enh,hf.rcost] using h.error p

end

end OAI.NumberTheory.Langlands.Price
