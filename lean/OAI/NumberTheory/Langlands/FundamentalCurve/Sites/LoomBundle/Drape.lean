module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Weave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Metric

/-!
# Pullback and metric dictionary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

variable {E : Display k} {S T : Type} {P : Sheet D S} {Q : Sheet E T}

section

/-- Connected object criterion: nonempty and indecomposable. -/
def Whole (H : Pre D) : Prop :=
  (∃ X : D.Test, Nonempty X.base.space ∧ Nonempty (H.obj X)) ∧
  ∀ a : Map H (bare D Bool), ∃ b : Bool, ∀ X s, a.app X s = ContinuousMap.const _ b

variable [TopologicalSpace S] [DiscreteTopology S]

theorem whole_letters [IsSite D] [Finite S] (test : ∃ X : D.Test, Nonempty X.base.space) :
    Whole (letters P) ↔ SheetConnected P := by
  constructor
  · rintro ⟨⟨X, ⟨x⟩, ⟨(s : C(_, S))⟩⟩, h⟩
    refine ⟨⟨s x⟩, fun a => ?_⟩
    obtain ⟨b, hb⟩ := h (write a)
    exact ⟨b, fun Y y t => ContinuousMap.ext_iff.mp (hb Y (ContinuousMap.const _ t)) y⟩
  rintro ⟨⟨s⟩, h⟩
  obtain ⟨X, hX⟩ := test
  refine ⟨⟨X, hX, ⟨ContinuousMap.const _ s⟩⟩, ?_⟩
  change ∀ a : Map (letters P) (letters (TransLaw.trivial D (Shuffle Bool))), _
  intro a
  obtain ⟨v, rfl⟩ := (write_bijective P _).2 a
  obtain ⟨b, hb⟩ := h v
  exact ⟨b, fun Y t => ContinuousMap.ext fun y => hb Y y _⟩

/-- Slicing labels are letter sections. -/
def stamp (P : Sheet D S) (X : D.Test) :
    (letters P).obj X ≃ P.slices.val X where
  toFun (s : C(_, S)) := ULift.up ⟨s, locallyDiscrete s.continuous⟩
  invFun v := (⟨v.down.val, v.down.property.continuous⟩ : C(_, S))
  left_inv _ := rfl
  right_inv _ := rfl

theorem stamp_res (P : Sheet D S) (f : X ⟶ Y) (s) :
    P.slices.map f (stamp P Y s) = stamp P X ((letters P).res f s) := rfl

theorem letters_pull (F : DisplayMap E D) {X Y : E.Test} (f : X ⟶ Y) (s) :
    (letters (P.pull F)).res f s = (letters P).res (F.map f) s :=
  ContinuousMap.ext fun x => by
    change _ = P.trans (F.map f) x ((show C(_, S) from s) (locMap (F.map f) x))
    rw [locMap_map]; rfl

end

variable (F : DisplayMap E D) (r : SheetMap Q (P.pull F))

/-- Action of the map on slices. -/
abbrev drape : DisplayMap (Slice Q) (Slice P) :=
  P.slices.lift ((base Q).comp F)
    (fun A => ULift.up ⟨fun x => r.val ((base Q).obj A) x (color A x),
      ((r.locally _).prodMk (lc_color A)).comp fun p => p.1 p.2⟩) (by
        intro A B g
        refine (P.slices_matches ..).mpr fun x => ?_
        rw [locMap_map]
        change r.val ((base Q).obj A) x (color A x) = _
        rw [color_map g, r.natural, locMap_map]
        rfl)

theorem drape_site [IsSiteMap F] : IsSiteMap (drape F r) :=
  inferInstance

variable [Fintype ι] [DecidableEq ι]

private theorem hem_at (T : TransLaw D (FrameGL ι)) (f : X ⟶ Y) (v : Vector Y ι) (x) :
    ((hem T).res f v : Vector X ι).down x =
      (T.trans f x).val.mulVec (v.down (locMap f x)) := rfl

theorem hem_pull (T : TransLaw D (FrameGL ι)) {X Y : E.Test} (f : X ⟶ Y) (v) :
    (hem (T.pull F)).res f v = (hem T).res (F.map f) v :=
  Vector.ext fun _ => by erw [hem_at, hem_at, locMap_map]; rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem weave_pull (V : SheetBundle P ι) {A B : (Slice Q).Test} (g : A ⟶ B) (v) :
    (weave ((V.pull F).reindex r)).res g v =
      (weave V).res ((drape F r).map g) v :=
  Vector.ext fun x => by
    rw [hem_at, hem_at, locMap_map]
    have e : (seam ((V.pull F).reindex r)).trans g x =
        (seam V).trans ((drape F r).map g) x := by
      simp only [seam, SheetBundle.reindex, ContinuousMap.coe_mk, locMap_map]
      rfl
    rw [e]

variable {j : Type} [Fintype j] [DecidableEq j]
  {V : SheetBundle P ι} {W : SheetBundle P j}

theorem weaveMap_pull (a : V.Hom W) (A : (Slice Q).Test) :
    (weaveMap ((a.pull F).reindex r)).app A = (weaveMap a).app ((drape F r).obj A) := rfl

/-- Hermitian metric on hem T, in its own frames. -/
@[ext] structure Texture (L : TransLaw D (FrameGL ι)) where
  val (X : D.Test) : C(X.base.space, PositiveForm ι)
  natural {X Y : D.Test} (f : X ⟶ Y) (x) :
    carryForm (L.trans f x) (val Y (locMap f x)) = val X x

/-- Metric on weave V. -/
def texture (m : V.Metric) : Texture (seam V) where
  val A := ⟨fun x => m.val ((base P).obj A) x (color A x),
    continuous_read (m.val ((base P).obj A)).continuous (lc_color A)⟩
  natural := by
    intro A B g x
    simp only [ContinuousMap.coe_mk]
    rw [color_map g]
    exact m.natural _ _ _

variable [IsSite D]

private theorem trace (a : Texture (seam V)) (A : (Slice P).Test)
    (f : (base P).obj A ⟶ X) (x) :
    carryForm (strand V A f x) (a.val (plain P X (dye A f x)) (locMap f x)) =
      a.val A x := by
  have h := one_dye (fun A f x => carryForm (strand V A f x)⁻¹ (a.val A x))
    (by
      intro A B g f x
      rw [strand_factor, ← a.natural g, ← carryForm_mul]
      simp) A f x
  simp only [strand, SheetBundle.mat_id, inv_one, carryForm_one] at h
  unfold strand
  rw [← h, ← carryForm_mul, mul_inv_cancel, carryForm_one]

theorem texture_bijective : Function.Bijective (texture (V := V)) := by
  constructor
  · intro a b h
    apply SheetBundle.Metric.ext
    funext X
    exact ContinuousMap.ext fun x => funext fun s =>
      congrArg (fun m => m.val (plain P X s) x) h
  intro a
  let m : V.Metric := {
    val X := ⟨fun x s => a.val (plain P X s) x,
      continuous_pi fun s => (a.val (plain P X s)).continuous⟩
    natural := by
      intro X Y f x s
      let A := plain P X (P.trans f x s)
      have ed : dye A f x = s := Shuffle.inv_apply_apply ..
      have h := trace a A f x
      rw [strand, ed] at h
      exact h
  }
  refine ⟨m, Texture.ext ?_⟩
  funext A
  refine ContinuousMap.ext fun x => ?_
  have h := trace a A (𝟙 _) x
  simp only [strand, SheetBundle.mat_id, carryForm_one, locMap_id] at h
  let z (s) := a.val (plain P ((base P).obj A) s) x
  have e : z (dye A (𝟙 _) x) = _ := h
  rw [dye_id] at e
  exact e

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
