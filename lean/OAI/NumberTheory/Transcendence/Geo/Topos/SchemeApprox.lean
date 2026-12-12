module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base

/-!
# Relative approximation and towers of sites

For a good tower of schemes we prove a relative version of approximation,
yielding the corresponding input to site continuity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Spread.Tower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter

universe u

section
variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]

omit [Stages I] in
private lemma exists_tower_of_pullback [OrderBot I] (X : Tower I)
    {A W : Scheme.{u}} {a : A ⟶ X.obj ⊥} [IsFP a]
    {w : W ⟶ X.obj ⊤} {p : W ⟶ A}
    (h : IsPullback p w a (X.map bot_le)) :
    ∃ (Y : Tower I) (v : ∀ i, Y.obj i ⟶ X.obj i),
      Y.Cartesian X v ∧ (∀ i, IsFP (v i)) ∧
      (⟨_, v ⊤⟩ : Σ T, T ⟶ X.obj ⊤) = ⟨_, w⟩ := by
  classical
  let D (i : I) := Σ' t : Σ T, T ⟶ X.obj i, Σ' p : t.1 ⟶ A, IsPullback p t.2 a (X.map bot_le)
  let d : ∀ i, D i := Function.update
    (fun _ => ⟨⟨_, pullback.snd ..⟩, _, .of_hasPullback ..⟩) ⊤
    ⟨⟨_, w⟩, p, h⟩
  have s := (cartesian_const a).ofPullback X.natural_bot (fun i => (d i).2.2)
  exact ⟨_, _, s,
    fun i => MorphismProperty.of_isPullback (P := @IsFP) (d i).2.2 inferInstance,
    show (d ⊤).1 = _ by simp [d]⟩

variable [Approximation.{u}] (X : Tower I) [X.Good]

/-- An fp scheme over the apex extends to a cartesian tower over a tail. -/
theorem exists_tower_fp {W : Scheme.{u}} (w : W ⟶ X.obj ⊤) [IsFP w] :
    ∃ (i : I) (hi : i ≠ ⊤)
      (Y : Tower (After hi)) (v : ∀ j, Y.obj j ⟶ (X.after hi).obj j),
      Y.Cartesian _ v ∧ (∀ j, IsFP (v j)) ∧
      (⟨_, v ⊤⟩ : Σ T, T ⟶ X.obj ⊤) = ⟨_, w⟩ := by
  obtain ⟨i, hi, A, a, p, _, h⟩ := (Approximation.descends X w).exists_stage
  exact ⟨i, hi, exists_tower_of_pullback (X.after hi) (a := a) h⟩

/-- Approximate an fp scheme W with a map to a locally fp target.
We can also preserve any property of the structure morphism which spreads.
-/
theorem descends_square
    (P : MorphismProperty Scheme.{u}) [Spreads P]
    {S U W : Scheme.{u}} {a : ∀ i, X.obj i ⟶ S}
    (ha : ∀ ⦃i j⦄ (e : i ≤ j), X.map e ≫ a i = a j)
    (u : U ⟶ S) [LocallyOfFinitePresentation u]
    (w : W ⟶ X.obj ⊤) [IsFP w] (hw : P w)
    (f : W ⟶ U) (hf : f ≫ u = w ≫ a ⊤) :
    ∀ᶠ i in stages I, ∃ (V : Scheme.{u}) (v : V ⟶ X.obj i) (g : W ⟶ V) (b : V ⟶ U),
      P v ∧ IsFP v ∧ IsPullback g w v (X.map le_top) ∧ b ≫ u = v ≫ a i ∧ g ≫ b = f := by
  obtain ⟨i, hi, Y, v, h, fp, e⟩ := X.exists_tower_fp w
  cases e
  rw [eventually_after hi]
  have : Y.Good := h.good fp
  have e (j : After hi) : Y.map bot_le ≫ v ⊥ ≫ a i = v j ≫ a j.val :=
    (h.w_assoc bot_le _).trans (congrArg (v j ≫ ·) (ha j.le))
  filter_upwards [h.spread P (fun _ => inferInstance) hw,
    Y.descends_map After.bot_ne u _ f (hf.trans (e ⊤).symm)] with j hp hb
  obtain ⟨_, b, he, hb⟩ := hb
  exact ⟨_, v j, _, b, hp, fp j, h le_top, hb.trans (e j), he⟩

/-- Approximate a square over projection to a stage. -/
theorem descends_square_stage
    (P : MorphismProperty Scheme.{u}) [Spreads P]
    {i : I} (hi : i ≠ ⊤) {U W : Scheme.{u}}
    (u : U ⟶ X.obj i) [LocallyOfFinitePresentation u]
    (w : W ⟶ X.obj ⊤) [IsFP w] (hw : P w)
    (f : W ⟶ U) (hf : f ≫ u = w ≫ X.map le_top) :
    ∀ᶠ j in stages I, ∃ (h : i ≤ j)
      (V : Scheme.{u}) (v : V ⟶ X.obj j) (g : W ⟶ V) (b : V ⟶ U),
      P v ∧ IsFP v ∧ IsPullback g w v (X.map le_top) ∧ b ≫ u = v ≫ X.map h ∧ g ≫ b = f := by
  rw [eventually_after hi]
  exact ((X.after hi).descends_square P (a := fun j => X.map j.le)
    (fun _ _ h => X.map_comp _ (After.mono h)) u w hw f hf).mono fun j h => ⟨j.le, h⟩

end

variable {J : Type} [Preorder J] [OrderTop J] [Stages J]

/-- Relative approximation for the criterion `OverTower.coherent_of_cone`. -/
theorem approximates [Approximation.{0}] (X : Tower J) [X.Good]
    (P : MorphismProperty Scheme.{0}) [Spreads P] :
    OverTower.Approximates X.cone (P ⊓ @IsFP) := by
  rintro i U W u w f ⟨-, hu⟩ ⟨hw, hp⟩ hf
  obtain ⟨j, hj, h, V, v, g, b, hv, hp, pb, e, e'⟩ :=
    (X.descends_square_stage P i.2 u w hw f hf).exists_stage
  exact ⟨⟨j, hj⟩, h, V, v, g, b, ⟨hv, hp⟩, pb, e, e'⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
