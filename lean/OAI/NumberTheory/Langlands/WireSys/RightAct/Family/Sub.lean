module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-!
# Subsystems of products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

namespace Family

variable (P : a.Family) [Finite I] [Finite J]

theorem attainClosed_sub (U : J → S.Sub) : (P.sub U).AttainClosed :=
  Sub.attainClosed_attain _

theorem image_le_sub (U : J → S.Sub) (j : J) :
    (P.axis j).image (U j) ≤ P.sub U :=
  (le_iSup (fun j => (P.axis j).image (U j)) j).trans (Sub.le_attain _)

theorem axis_mem_sub (U : J → S.Sub) (j : J) {p : S.pred X} (hp : (U j).mem p) :
    (P.sub U).mem (P.axis j p) :=
  P.image_le_sub U j (Emb.app_mem_image.mpr hp)

theorem sub_le {U : J → S.Sub} {V : (P.D J).Sub} (hv : V.AttainClosed)
    (h : ∀ j, (P.axis j).image (U j) ≤ V) :
    P.sub U ≤ V :=
  Sub.attain_le (iSup_le h) hv

theorem sub_le_attain_iff {U : J → S.Sub} {V : (P.D J).Sub} (hv : V.AttainClosed) :
    P.sub U ≤ V ↔ ∀ j, (P.axis j).image (U j) ≤ V :=
  ⟨fun h j => (P.image_le_sub U j).trans h, P.sub_le hv⟩

theorem sub_mono : Monotone (P.sub (J := J)) :=
  fun _ U h => P.sub_le (P.attainClosed_sub U) (fun j =>
    ((P.axis j).image_mono (h j)).trans (P.image_le_sub U j))

theorem sub_attain (U : J → S.Sub) :
    P.sub (fun j => (U j).attain) = P.sub U :=
  le_antisymm (P.sub_le (P.attainClosed_sub U) (fun j => Emb.image_le_iff.mpr
    (Sub.attain_le (Emb.image_le_iff.mp (P.image_le_sub U j))
      ((P.axis j).attainClosed_comap (P.attainClosed_sub U)))))
    (P.sub_mono (fun j => (U j).le_attain))

theorem sub_iSup {ι : Sort*} (U : ι → J → S.Sub) :
    P.sub (fun j => ⨆ i, U i j) = (⨆ i, P.sub (U i)).attain := by
  apply le_antisymm
  · refine P.sub_le (Sub.attainClosed_attain _) (fun j => ?_)
    rw [Emb.image_iSup]
    exact (iSup_mono (fun i => P.image_le_sub (U i) j)).trans (Sub.le_attain _)
  · exact Sub.attain_le (iSup_le fun i => P.sub_mono fun j => le_iSup (U · j) i)
      (P.attainClosed_sub _)

theorem sub_sup (U V : J → S.Sub) :
    P.sub (U ⊔ V) = (P.sub U ⊔ P.sub V).attain := by
  apply le_antisymm
  · refine P.sub_le (Sub.attainClosed_attain _) (fun j => ?_)
    rw [Pi.sup_apply, Emb.image_sup]
    exact (sup_le_sup (P.image_le_sub U j) (P.image_le_sub V j)).trans (Sub.le_attain _)
  · exact Sub.attain_le (sup_le (P.sub_mono le_sup_left) (P.sub_mono le_sup_right))
      (P.attainClosed_sub _)

theorem sub_bot : P.sub (J := J) ⊥ = (⊥ : (P.D J).Sub).attain := by
  simp [sub]

theorem sub_eq_of_isolating (U V : J → S.Sub) (y : J)
    (h : V ≤ U) (k : ∀ j ≠ y, U j ≤ V j) :
    P.sub U = ((P.axis y).image (U y) ⊔ P.sub V).attain := by
  apply le_antisymm
  · refine P.sub_le (Sub.attainClosed_attain _) (fun j => le_trans ?_ (Sub.le_attain _))
    by_cases e : j = y
    · subst j; exact le_sup_left
    · exact le_sup_of_le_right (((P.axis j).image_mono (k j e)).trans (P.image_le_sub V j))
  · exact Sub.attain_le (sup_le (P.image_le_sub U y) (P.sub_mono h))
      (P.attainClosed_sub U)

variable [P.Valid]

instance (U : J → S.Sub) : (P.sub U).sys.Attained :=
  (P.attainClosed_sub U).attained

@[simp] theorem sub_top : P.sub (J := J) ⊤ = ⊤ := by
  simp [sub, P.generated]

theorem stable_sub {U : J → S.Sub} (h : ∀ j, a.Stable (U j)) :
    (P.action J).Stable (P.sub U) := by
  apply Stable.attain (stable_iSup _)
  intro j z X p hp
  obtain ⟨q, hq, rfl⟩ := Emb.mem_image.mp hp
  rw [P.act_axis]
  exact Emb.app_mem_image.mpr (h j (z j) hq)

theorem sub_le_fix {U : J → S.Sub} (s : Set (J → G))
    (h : ∀ j, U j ≤ a.fix ((· j) '' s)) :
    P.sub U ≤ (P.action J).fix s :=
  P.sub_le ((P.action J).attainClosed_fix _) fun j =>
    Emb.image_le_iff.mpr fun _ _ hp z hz => by
      rw [P.act_axis, h j hp (z j) ⟨z, hz, rfl⟩]

theorem image_reindex_sub (f : I ↪ J) (U : I → S.Sub) :
    (P.reindex f).image (P.sub U) = (⨆ i, (P.axis (f i)).image (U i)).attain := by
  rw [sub, Emb.image_attain, Emb.image_iSup]
  congr 1
  refine iSup_congr fun i => ?_
  ext
  simp only [Emb.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, (P.reindex_axis ..).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, P.reindex_axis ..⟩

theorem reindex_sub_le (f : I ↪ J) {U : I → S.Sub} {V : J → S.Sub}
    (h : U ≤ V ∘ f) :
    (P.reindex f).image (P.sub U) ≤ P.sub V := by
  rw [P.image_reindex_sub]
  exact Sub.attain_le (iSup_le fun i => ((P.axis (f i)).image_mono (h i)).trans
    (P.image_le_sub V _)) (P.attainClosed_sub V)

theorem reindex_sub_eq (f : I ↪ J) (V : J → S.Sub)
    (h : ∀ j ∉ Set.range f, V j = ⊥) :
    (P.reindex f).image (P.sub (V ∘ f)) = P.sub V := by
  refine le_antisymm (P.reindex_sub_le f le_rfl) ?_
  rw [P.image_reindex_sub]
  apply P.sub_le (Sub.attainClosed_attain _)
  intro j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact (le_iSup (fun i => (P.axis (f i)).image (V (f i))) i).trans (Sub.le_attain _)
  · simp [h j hj]

theorem continuous [TopologicalSpace G] (h : a.IsContinuous) (J : Type) [Finite J] :
    (P.action J).IsContinuous := by
  intro X q
  apply (Emb.mem_continuousLocus ..).mp
  have : (⊤ : (P.D J).Sub) ≤ Emb.continuousLocus (P.action J).act := by
    rw [← P.generated]
    refine Sub.attain_le (iSup_le fun j => Emb.range_le_iff.mpr fun p => ?_)
      (Emb.attainClosed_continuousLocus _)
    apply (Emb.mem_continuousLocus ..).mpr
    simp only [P.act_axis]
    exact (P.axis j).isometry.continuous.comp ((h p).comp (continuous_apply j))
  exact this trivial

end Family
end OAI.NumberTheory.Langlands.WireSys.RightAct
