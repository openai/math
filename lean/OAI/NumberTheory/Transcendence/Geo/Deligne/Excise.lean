module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Excision pairs and valuation points -/
@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z X' Y' Z' : Scheme.{u}}
variable {i : Z ⟶ X} {f : Y ⟶ X}
variable {V : Type u} [CommRing V]

section Val

variable [IsDomain V] [ValuationRing V]

lemma Scheme.Hom.existsUnique_val (f : Y ⟶ X) [hf : IsProper f]
    {K : Type u} [Field K] [Algebra V K] [IsFractionRing V K]
    (x : X.pt V) (y : Y.pt K) (e : f.pt y = x.map (algebraMap V K)) :
    ∃! z, f.pt z = x ∧ z.map (algebraMap V K) = y := by
  let s : ValuativeCommSq f := { R := V, K := K, i₁ := y.hom, i₂ := x.hom,
                                  commSq := ⟨congrArg pt.hom e⟩ }
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨u⟩ := hf.1.1.1 s
  let d : s.commSq.LiftStruct := u.default
  exact ⟨⟨d.l⟩, ⟨pt.ext d.fac_right, pt.ext d.fac_left⟩, fun z h =>
    pt.ext <| congrArg CommSq.LiftStruct.l <| u.uniq
      ⟨z.hom, congrArg pt.hom h.2, congrArg pt.hom h.1⟩⟩

lemma IsProperExcision.existsUnique_val (h : IsProperExcision i f)
    (x : X.pt V) (hx : x ∉ Set.range i.pt) :
    ∃! y, f.pt y = x := by
  have := h.closed
  have := h.proper
  let x' := x.map (algebraMap V (FractionRing V))
  have h' : x' ∉ Set.range i.pt := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (i.existsUnique_val x z hz).exists
    exact hx ⟨w, hw.1⟩
  obtain ⟨y, hy, uniq⟩ := h.lifts x' h'
  obtain ⟨w, hw, un⟩ := f.existsUnique_val x y hy
  refine ⟨w, hw.1, fun z hz => un z ⟨hz, uniq _ ?_⟩⟩
  change f.pt _ = x'
  rw [Scheme.pt.pt_map, hz]

end Val

lemma IsOpenExcision.existsUnique_local (h : IsOpenExcision i f) [IsLocalRing V]
    (x : X.pt V) (hx : x ∉ Set.range i.pt) :
    ∃! y, f.pt y = x := by
  have := h.left
  have := h.right
  have hi : x.map (IsLocalRing.residue V) ∉ Set.range i.pt := by
    rwa [Scheme.pt.mem_range_pt_iff, Scheme.pt.support_map, ← Scheme.pt.mem_range_pt_iff]
  have hf := (h.lifts _ hi).exists
  change _ ∈ Set.range f.pt at hf
  rw [Scheme.pt.mem_range_pt_iff, Scheme.pt.support_map, ← Scheme.pt.mem_range_pt_iff] at hf
  obtain ⟨y, hy⟩ := hf
  exact ⟨y, hy, fun _ hz => f.pt_injective (hz.trans hy.symm)⟩

lemma IsMVExcision.existsUnique_val (h : IsMVExcision i f) [IsDomain V] [ValuationRing V]
    (x : X.pt V) (hx : x ∉ Set.range i.pt) :
    ∃! y, f.pt y = x :=
  h.elim (fun h => h.existsUnique_val x hx) (fun h => h.existsUnique_local x hx)

lemma IsExcision.mono (h : IsExcision i f) : Mono i := by
  rcases h with h|h
  · have := h.closed; infer_instance
  · have := h.openImm; infer_instance

lemma IsMVExcision.mono (h : IsMVExcision i f) : Mono i :=
  h.isExcision.mono

section BaseChange

variable {i' : Z' ⟶ X'} {f' : Y' ⟶ X'} {u : X' ⟶ X} {v : Z' ⟶ Z} {w : Y' ⟶ Y}

lemma ExcisionOnPoints.baseChange (h : ExcisionOnPoints i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    ExcisionOnPoints i' f' := by
  intro K _ x hx
  have hi' : u.pt x ∉ Set.range i.pt := by
    rintro ⟨z, hz⟩
    exact hx ⟨_, hi.ptLift_snd z x hz⟩
  obtain ⟨y, hy, un⟩ := h (u.pt x) hi'
  refine ⟨_, hf.ptLift_snd y x hy, fun y' hy' => hf.pt_ext ?_ ?_⟩
  · rw [hf.ptLift_fst]
    exact un _ ((hf.pt_comm _).trans (congrArg u.pt hy'))
  · rw [hf.ptLift_snd]
    exact hy'

lemma IsProperExcision.baseChange (h : IsProperExcision i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    IsProperExcision i' f' where
  closed := MorphismProperty.of_isPullback hi h.closed
  proper := MorphismProperty.of_isPullback hf h.proper
  lifts := ExcisionOnPoints.baseChange h.lifts hi hf

lemma IsNisExcision.baseChange (h : IsNisExcision i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    IsNisExcision i' f' where
  openImm := MorphismProperty.of_isPullback hi h.openImm
  etale := MorphismProperty.of_isPullback hf h.etale
  lifts := ExcisionOnPoints.baseChange h.lifts hi hf

lemma IsOpenExcision.baseChange (h : IsOpenExcision i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    IsOpenExcision i' f' where
  left := MorphismProperty.of_isPullback hi h.left
  right := MorphismProperty.of_isPullback hf h.right
  lifts := ExcisionOnPoints.baseChange h.lifts hi hf

lemma IsExcision.baseChange (h : IsExcision i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    IsExcision i' f' :=
  Or.imp (fun h => h.baseChange hi hf) (fun h => h.baseChange hi hf) h

lemma IsMVExcision.baseChange (h : IsMVExcision i f)
    (hi : IsPullback v i' i u) (hf : IsPullback w f' f u) :
    IsMVExcision i' f' :=
  Or.imp (fun h => h.baseChange hi hf) (fun h => h.baseChange hi hf) h

end BaseChange

/-- The excision property also holds on relative points. -/
lemma SFT.existsUnique_pt_of_val
    {S : Scheme.{u}} {Z X Y : SFT S} {i : Z ⟶ X} {f : Y ⟶ X}
    (h : IsMVExcision i.hom f.hom)
    [IsDomain V] [ValuationRing V] {s : S.pt V}
    (x : X.pt s) (hx : x ∉ Set.range i.pt) :
    ∃! y, f.pt y = x := by
  have hi : x.val ∉ Set.range i.hom.pt := by
    rintro ⟨z, hz⟩
    exact hx ⟨⟨z, by rw [← i.pt_over, hz, x.property]⟩, Subtype.ext hz⟩
  obtain ⟨y, hy, un⟩ := h.existsUnique_val x.val hi
  exact ⟨⟨y, by rw [← f.pt_over, hy, x.property]⟩, Subtype.ext hy,
    fun y' hy' => Subtype.ext (un _ (congrArg Subtype.val hy'))⟩

end AlgebraicGeometry
