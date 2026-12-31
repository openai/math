module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Spectral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Chamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Clear

/-!
# Recognizing prime loci through a finite sheet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites Apiary Radio Shape

variable {k : Type} [Field k]

variable {D : Clock k} {S : Type} (P : Sheet D.floor S)

abbrev fly (D : Clock k) (t : Time) (U : D.site.Patch) :=
  U.restrict (D.deck.move t)

lemma fly_tag (U : D.site.Patch) {t} {X : D.site.Test} {y : D.site.Obj X.base} (f : D.foot X ⟶ D.foot ⟨_,y⟩)
    (e : D.deck.tag f = t) (h : baseMap f = 𝟙 _) :
    (fly D t U).on X = U.on ⟨_,y⟩ := by
  obtain ⟨g,rfl⟩ := D.deck.factor t f e
  rw [baseMap_comp,Deck.base_shift,DisplayMap.base_map,Category.id_comp] at h
  have m := U.map g
  rw [h] at m
  exact m.symm

lemma fly_one (U : D.site.Patch) : fly D 1 U = U :=
  Display.Patch.ext fun X => fly_tag U (𝟙 (D.foot X)) (D.deck.tag_id _) (baseMap_id _)

lemma fly_mul (t s) (U : D.site.Patch) :
    fly D (t*s) U = fly D t (fly D s U) :=
  Display.Patch.ext fun X => fly_tag U (D.deck.shift t X ≫ D.deck.shift s _)
    (by simp [mul_comm]) (by simp)

lemma land (t) (U : D.site.Patch) : fly D t⁻¹ (fly D t U) = U := by
  rw [← fly_mul,inv_mul_cancel,fly_one]

lemma takeoff (t) (U : D.site.Patch) : fly D t (fly D t⁻¹ U) = U := by
  rw [← fly_mul,mul_inv_cancel,fly_one]

abbrev flight (D : Clock k) (t : Time) : D.site.Patch ≃o D.site.Patch where
  toFun := fly D t
  invFun := fly D t⁻¹
  left_inv := land t
  right_inv := takeoff t
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_,fun h => Display.Patch.restrict_mono h _⟩
    rw [← land t a,← land t b]
    exact Display.Patch.restrict_mono h _

abbrev liftPatch (U : D.site.Patch) : (chamber P).site.Patch := up (pane P) U

variable [Finite S]

abbrev reduce (U : (chamber P).site.Patch) := spectral U

theorem lift_le (U W) : liftPatch P W ≤ U ↔ W ≤ reduce P U := up_le ..

theorem reduce_fly (t U) :
    reduce P (fly (chamber P) t U) = fly D t (reduce P U) := by
  suffices ∀ W, W ≤ reduce P (fly (chamber P) t U) ↔ W ≤ fly D t (reduce P U) from
    ((this _).mp le_rfl).antisymm ((this _).mpr le_rfl)
  intro W
  exact (lift_le ..).symm.trans ((flight _ _).symm_apply_le.symm.trans
    ((lift_le ..).trans (flight _ _).symm_apply_le))

private lemma returns {W} (c : IsCoatom W) {U : (chamber P).site.Patch}
    (h : U ∈ rays (pane P) W) {t} (e : fly D t W = W) :
    ∃ m : ℕ, 0 < m ∧ fly (chamber P) (t ^ m) U = U := by
  have orb (m : ℕ) : fly (chamber P) (t ^ m) U ∈ rays (pane P) W := by
    induction m with
    | zero => simpa only [pow_zero,fly_one]
    | succ m ih =>
      rw [pow_succ',fly_mul]
      exact ⟨((flight (chamber P) t).isCoatom_iff _).mpr ih.1,
        e ▸ (show liftPatch P (fly D t W) ≤ _ from (flight (chamber P) t).monotone ih.2)⟩
  have : Finite (rays (pane P) W) := (spectrum (pane P) c).1
  let f (m : ℕ) : rays (pane P) W := ⟨_,orb m⟩
  obtain ⟨i,j,l,z⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,n,z⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact (lt_or_gt_of_ne n).elim (fun l => ⟨_,_,l,z⟩) (fun l => ⟨_,_,l,z.symm⟩)
  refine ⟨j-i,Nat.sub_pos_of_lt l,(flight _ (t ^ i)).injective ?_⟩
  change fly _ _ _ = _
  rw [← fly_mul,← pow_add,Nat.add_sub_of_le l.le]
  exact congrArg Subtype.val z.symm

abbrev glass (D : Clock k) := FilterGlass D.deck

theorem glass_reduce {p U} (h : U ∈ glass (chamber P) p) :
    reduce P U ∈ glass D p := by
  refine ⟨fun t => (reduce_fly ..).symm.trans (congrArg _ (h.1 t)),
    spectral_thin h.2.1,fun W l c q n hn e => ?_⟩
  obtain ⟨V,v,j⟩ := (spectrum (pane P) c).2 _ l
  obtain ⟨m,hm,t⟩ := returns P c v e
  rw [← pow_mul] at t
  exact h.2.2 V j v.1 q _ (Nat.mul_pos hn hm) t

theorem glass_lift {p W} (h : W ∈ glass D p) :
    liftPatch P W ∈ glass (chamber P) p :=
  ⟨fun _ => congrArg (liftPatch P) (h.1 _),
    fun _ => (down (pane P)).view.comapLocally (h.2.1 _),
    fun _ l c q n hn e =>
      h.2.2 _ ((lift_le _ _ _).mp l) (spectral_co c) q n hn
        ((reduce_fly ..).symm.trans (congrArg _ e))⟩

theorem glass_chamber {p W} (h : IsLeast (glass D p) W) :
    IsLeast (glass (chamber P) p) (liftPatch P W) :=
  ⟨glass_lift P h.1, fun _ g => (lift_le ..).mpr (h.2 (glass_reduce P g))⟩

/-- Intrinsic locator. Only used in cases where a least element exists. -/
@[no_expose] def filterPanel (D : Clock k) (p : Nat.Primes) : D.site.Patch :=
  Classical.epsilon (IsLeast (glass D p))

variable {l : Type} [Field l] {E : Clock l} {e : Retag k l} (r : Link e D E)

theorem located (d : r.Dense) {p W} (h : IsLeast (glass E p) W) :
    W.view r.top = filterPanel D p := by
  unfold Link.Dense at d
  let i := Display.Patch.viewIso r.top
  have spin V t : (i V).restrict (D.deck.move t) = i (V.restrict (E.deck.move t)) :=
    r.rotate ..
  have test V : i V ∈ glass D p ↔ V ∈ glass E p := by
    simp only [glass,FilterGlass,Set.mem_ofPred_eq,Monitor.Stands,Monochrome]
    rw [i.surjective.forall]
    simp_rw [spin,i.isCoatom_iff,i.le_iff_le,i.injective.eq_iff]
    exact and_congr .rfl (and_congr (thin_view ..) .rfl)
  have g : IsLeast (glass D p) (i W) := by
    refine ⟨(test _).mpr h.1, fun U t => ?_⟩
    obtain ⟨V,rfl⟩ := i.surjective U
    exact i.monotone (h.2 ((test _).mp t))
  exact g.unique (Classical.epsilon_spec ⟨_,g⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
