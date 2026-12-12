module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeProof
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsTest

/-! # Effective subschemes

Part of the proof of SubAPI. Opens and ideals. In particular we achieve
enumeration by searching over schemes and immersions.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.SubProof

open AGFrame Symbolic

attribute [local effect] SchProof.immTests

/-! ## Opens -/

lemma empty : GoalOf @SubAPI.empty := by
  eff_intro' R X
  eff_semi_via EveryPt X fun _ _ _ _ => False
  · eff
  · exact ⟨fun h => ⟨fun x => h (X.X.ptOs x)⟩,fun h _ _ _ x => h.false x.support⟩

@[scoped effect] lemma openLE : GoalOf @SubAPI.openLE := by
  eff_intro' R X U V
  eff_semi_via EveryPt X fun _ _ _ x => x.support ∈ U → x.support ∈ V
  · eff
  · exact ⟨fun h x => by simpa using h (X.X.ptOs x),fun h _ _ _ _ => @h _⟩

lemma openConst : GoalOf @SubAPI.openConst := by
  eff_intro' R X
  eff_split
  · eff
  · eff_aux eff_apply introOpen
    simp; eff

open TopologicalSpace

lemma openBin : GoalOf @SubAPI.openBin := by
  eff_intro' R X U V
  eff_split
  · eff_aux eff_apply introOpen
    simp only [Opens.mem_sup]; eff
  · eff_aux eff_apply introOpen
    simp only [Opens.mem_inf]; eff

lemma openInf : GoalOf @SubAPI.openInf := by
  eff_intro' R X ι +alg U
  have := SyntaxEff.fin_finite alg.can
  eff_split
  · eff_aux eff_apply introOpen
    simp only [Opens.mem_iSup]; eff
  · eff_aux eff_apply introOpen
    eff_intro' A ρ G x _
    eff_kvia ∀ i, x.support ∈ U i
    · eff
    · rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      rfl


@[scoped effect] lemma openPreimage : GoalOf @SubAPI.openPreimage := by
  eff_intro' R S X Y f V
  eff_aux eff_apply introOpen
  eff_intro' A ρ G x _
  eff_kvia (f.pt x).support ∈ V
  · eff
  · rfl

@[scoped effect] lemma openSub : GoalOf @SubAPI.openSub := by
  eff_intro' R X U
  eff_change monoData (X.openImm U)
  eff_aux eff_apply introMonoData
  simp only [Scheme.pt.mem_range_pt_iff,openImm_hom,Scheme.Opens.range_ι,SetLike.mem_coe]
  eff

@[local effect] lemma opensRange :
    Can (ER R, ESCH R X Y, INPUT f : X ⟶ Y, ALL [IsOpenImmersion f.hom],
      getE f.hom.opensRange) := by
  eff_intro' R X Y f
  eff_aux eff_apply introOpen
  eff_intro' A ρ G y _
  eff_kvia y ∈ Set.range f.hom.pt
  · eff
  · exact Scheme.pt.mem_range_pt_iff ..

section
variable [SchAPI]

lemma openRange : GoalOf @SubAPI.openRange := by
  eff_intro' R X Y f
  eff_split
  · eff
  · eff_intro U
    have : IsOpenImmersion (X.openImm U ≫ f).hom := by rw [comp_hom]; infer_instance
    eff_via (X.openImm U ≫ f).hom.opensRange
    · eff
    · apply SetLike.coe_injective
      change Set.range (f.hom ∘ U.ι) = f.hom '' (U : Set X.X)
      rw [Set.range_comp,U.range_ι]


@[scoped effect] lemma opens : GoalOf @SubAPI.opens := by
  eff_intro' R X
  eff_split
  · eff_enum fun p : (Σ Y : DSch R, {f : Y.obj ⟶ X // IsOpenImmersion f.hom}) =>
      letI := p.2.2; p.2.1.hom.opensRange
    · exact fun U => ⟨⟨display (X.openSub U), X.openImm U,
          inferInstanceAs (IsOpenImmersion (X.openImm U).hom)⟩,
        SetLike.coe_injective U.range_ι⟩
    · eff
    · eff_intro p
      have := p.2.2
      eff_change getE p.2.1.hom.opensRange
      eff
  · eff_intro U V
    rw [le_antisymm_iff]
    eff

lemma openIncl : GoalOf @SubAPI.openIncl := by
  eff_intro' R X U V h
  eff_apply SchEff.cancelMono (_h := X.openIncl_imm h) <;> eff

lemma openLift : GoalOf @SubAPI.openLift := by
  eff_intro' R X Y f V h
  eff_apply SchEff.cancelMono (_h := f.openLift_imm V h) <;> eff

lemma openMap : GoalOf @SubAPI.openMap := by
  eff_intro' R X Y f U V h
  eff_apply SchEff.cancelMono (_h := f.openSub_imm U V h) <;> eff

@[local effect] lemma cartOpen : GoalOf @SubAPI.cartOpen := by
  eff_intro' R S X Y u a U V h
  eff_apply SchEff.cancelCart (_h := a.comm_openImm h) <;> eff

lemma bcOpen [FullMapAPI] : GoalOf @SubAPI.bcOpen := by
  eff_intro' R S Y u V
  unfold baseChangeOpenIso; eff


lemma immersion : GoalOf @SubAPI.immersion := by
  eff_intro' R X Y f
  eff_split
  · eff
  eff_split
  · eff
  eff_semi_via ∃ (U : Y.X.Opens) (g : X ⟶ Y.openSub U),
    IsClosedImmersion g.hom ∧ g ≫ Y.openImm U = f
  · eff
  · constructor
    · rintro ⟨_,_,_,rfl⟩
      rw [comp_hom]; infer_instance
    · intro h
      refine ⟨f.hom.coborderRange, ⟨f.hom.liftCoborder, ?_⟩,
        (inferInstance : IsClosedImmersion f.hom.liftCoborder),
        Hom.ext f.hom.liftCoborder_ι⟩
      change f.hom.liftCoborder ≫ f.hom.coborderRange.ι ≫ _ = _
      rw [f.hom.liftCoborder_ι_assoc,f.over]

end

/-! ## Ideals -/

open Scheme.IdealSheafData

@[scoped effect] lemma idealPreimage : GoalOf @SubAPI.idealPreimage := by
  eff_intro' R S X Y f I
  eff_aux eff_apply introIdeal
  simp only [← eval_pt]
  eff

lemma idealConst : GoalOf @SubAPI.idealConst := by
  eff_intro' R X
  eff_split
  · eff_aux eff_apply introIdeal
    simp [eval_top]; eff
  · eff_aux eff_apply introIdeal
    simp [eval_bot]; eff

lemma idealSup : GoalOf @SubAPI.idealSup := by
  eff_intro' R X I J
  eff_aux eff_apply introIdeal
  simp only [eval_sup,sup_eq_bot_iff]
  eff

lemma idealISup : GoalOf @SubAPI.idealISup := by
  eff_intro' R X ι I
  eff_aux eff_apply introIdeal
  simp only [eval_iSup,iSup_eq_bot]
  eff


lemma ideal_zero_iff {R : Type} [CommRing R] (X : SchFT R) (I : X.X.IdealSheafData) :
    I = ⊥ ↔ EveryPt X (fun _ _ _ x => I.eval x = ⊥) := by
  constructor
  · rintro rfl; intro _ _ _; exact eval_bot
  · intro h
    refine ext_stalk fun x => ?_
    rw [stalk_bot,← eval_ptOs]
    exact h _

@[scoped effect] lemma leKer : GoalOf @SubAPI.leKer := by
  eff_intro' R S X Y f J
  rw [← Scheme.IdealSheafData.map_bot, le_map_iff_comap_le, le_bot_iff,
    ideal_zero_iff X]
  eff

@[scoped effect] lemma closedSub : GoalOf @SubAPI.closedSub := by
  eff_intro' R X I
  eff_change monoData (X.closedImm I)
  eff_aux eff_apply introMonoData
  simp only [closedImm_hom]; eff

@[scoped effect] lemma idealLE [FullMapAPI] : GoalOf @SubAPI.idealLE := by
  eff_intro' R X I J
  eff_semi_via I ≤ (X.closedImm J).hom.ker
  · eff
  · simp

@[scoped effect] lemma kerRule : GoalOf @SubAPI.ker := by
  eff_intro' R X Y f
  eff_aux eff_apply introIdeal
  eff_intro' A ρ G y _
  eff_kvia y ∈ Set.range f.hom.pt
  · eff
  · exact (eval_ker_eq_bot_iff ..).symm

section
variable [SchAPI]


@[scoped effect] lemma ideals [FullMapAPI] : GoalOf @SubAPI.ideals := by
  eff_intro' R X
  eff_split
  · eff_enum fun p : (Σ Y : DSch R, {f : Y.obj ⟶ X // IsClosedImmersion f.hom}) =>
      p.2.1.hom.ker
    · exact fun I => ⟨⟨display (X.closedSub I), X.closedImm I,
          inferInstanceAs (IsClosedImmersion (X.closedImm I).hom)⟩,
        X.ker_closedImm I⟩
    · eff
    · eff_intro p
      have := p.2.2
      eff
  · eff_intro I J
    rw [le_antisymm_iff]
    eff

lemma closedIncl : GoalOf @SubAPI.closedIncl := by
  eff_intro' R X U V h
  eff_apply SchEff.cancelMono (_h := X.closedIncl_imm h) <;> eff

lemma closedLift : GoalOf @SubAPI.closedLift := by
  eff_intro' R X Y f V h
  eff_apply SchEff.cancelMono (_h := f.closedLift_imm V h) <;> eff

lemma closedMap : GoalOf @SubAPI.closedMap := by
  eff_intro' R X Y f U V h
  eff_apply SchEff.cancelMono (_h := f.closedSub_imm U V h) <;> eff

@[local effect] lemma cartClosed : GoalOf @SubAPI.cartClosed := by
  eff_intro' R S X Y u a U V h
  eff_apply SchEff.cancelCart (_h := a.comm_closedImm h) <;> eff

lemma bcClosed [FullMapAPI] : GoalOf @SubAPI.bcClosed := by
  eff_intro' R S Y u V
  unfold baseChangeClosedIso; eff


end

/-! ## Pullback test -/

lemma pullback_iff {R : Type} [CommRing R] {X Y Z W : SchFT R}
    (f : X ⟶ Y) (g : X ⟶ Z) (i : Y ⟶ W) (j : Z ⟶ W) :
    IsPullback f.hom g.hom i.hom j.hom ↔
      f ≫ i = g ≫ j ∧ EverySp R (fun _ _ _ s =>
        (∀ x x' : X.pt s, f.pt x = f.pt x' → g.pt x = g.pt x' → x = x') ∧
        (∀ y : Y.pt s, ∀ z : Z.pt s, i.pt y = j.pt z →
          ∃ x, f.pt x = y ∧ g.pt x = z)) := by
  constructor
  · intro h
    refine ⟨Hom.ext h.w, ?_⟩
    intro _ _ _ s
    constructor
    · exact fun _ _ a b => Subtype.ext (h.pt_ext (congrArg Subtype.val a)
        (congrArg Subtype.val b))
    · intro y z e
      have he := congrArg Subtype.val e
      exact ⟨⟨h.ptLift y.val z.val he,
        by erw [← f.pt_over, h.ptLift_fst, y.2]⟩,
        Subtype.ext (h.ptLift_fst y.val z.val he),Subtype.ext (h.ptLift_snd y.val z.val he)⟩
  · rintro ⟨h,p⟩
    refine IsPullback.of_localPt (congrArg Hom.hom h) ?_ ?_
    · intro _ _ _ x y hf hg
      have : X.π.pt x = X.π.pt y := by rw [← f.pt_over,hf,f.pt_over]
      exact congrArg Subtype.val ((p _).1 ⟨x,this⟩ ⟨y,rfl⟩ (Subtype.ext hf) (Subtype.ext hg))
    · intro _ _ _ y z e
      have : Y.π.pt y = Z.π.pt z := by rw [← i.pt_over,e,j.pt_over]
      obtain ⟨x,e,g⟩ := (p _).2 ⟨y,this⟩ ⟨z,rfl⟩ (Subtype.ext e)
      exact ⟨x.1, congrArg Subtype.val e, congrArg Subtype.val g⟩

lemma pbTest [SchAPI] : GoalOf @SubAPI.pullback := by
  eff_intro' R X Y Z W f g i j
  rw [pullback_iff]; eff

end OAI.NumberTheory.Transcendence.Effective.SubProof
