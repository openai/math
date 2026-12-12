module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Group objects ↔ AGp

Correspondence of group structures (on any separated finite type S-scheme)
and morphisms, in particular of endomorphism rings.

* `G.over : Over S`, with commutative `GrpObj` instance (`overGrp`);
  group law gives that on points of `G` via `evalOver_mul`.
* `fromCommOver`: converse construction from an object of `Over S`
  with commutative `GrpObj` structure and separated finite type
  projection. The constructions are inverse.
* `overHomEquiv` identifies morphisms in `AGp S` with morphisms of
  group objects. Respects addition and composition (`asOver_add`,
  `asOver_comp`). Thus `G.End` really is the endomorphism ring.
* `isSeparated_of_over_field`: separatedness is automatic over a field.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {R : Type} [CommRing R] {s : S.pt R}

/-- Yields our Mathlib group scheme. -/
def over (G : AGp S) : Over S := Over.mk G.alg.π

def evalOverRaw (X : Over S) (s : S.pt R) :
    (Over.mk s.hom ⟶ X) ≃ X.hom.fiberPt s where
  toFun f := ⟨⟨f.left⟩, Scheme.pt.ext f.w⟩
  invFun x := Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property)
  left_inv _ := rfl
  right_inv _ := rfl

def evalOver (G : AGp S) (s : S.pt R) : (Over.mk s.hom ⟶ G.over) ≃ G.pt s :=
  (evalOverRaw G.over s).trans (G.rawEquiv s).symm

variable (G H : AGp S)

lemma evalOver_val (f : Over.mk s.hom ⟶ G.over) :
    (G.evalOver s f).val.hom = f.left := rfl

lemma ext_evalOver {X : Over S} {f g : X ⟶ G.over}
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R) (x : Over.mk s.hom ⟶ X),
      G.evalOver s (x ≫ f) = G.evalOver s (x ≫ g)) : f = g := by
  ext1
  apply Scheme.Hom.ext_pt
  intro R _ x
  exact congrArg pt.val (h (X.hom.pt x) (Over.homMk x.hom rfl))

def mulOver : G.over ⊗ G.over ⟶ G.over := Over.homMk _ G.addHom.over
def oneOver : 𝟙_ _ ⟶ G.over := Over.homMk _ G.zeroHom.over
def invOver : G.over ⟶ G.over := Over.homMk _ G.negHom.over

lemma eval_mulOver (f : Over.mk s.hom ⟶ G.over ⊗ G.over) :
    G.evalOver s (f ≫ G.mulOver) =
      G.evalOver s (f ≫ fst _ _) + G.evalOver s (f ≫ snd _ _) :=
  run_addHom (evalOverRaw _ s f)

lemma eval_oneOver (f : Over.mk s.hom ⟶ 𝟙_ _) : G.evalOver s (f ≫ G.oneOver) = 0 :=
  run_zeroHom (evalOverRaw _ s f)

lemma eval_invOver (f : Over.mk s.hom ⟶ G.over) :
    G.evalOver s (f ≫ G.invOver) = -(G.evalOver s f) :=
  run_negHom (evalOverRaw _ s f)

instance overGrp : GrpObj G.over where
  mul := G.mulOver
  one := G.oneOver
  inv := G.invOver
  one_mul := by
    refine G.ext_evalOver fun s x => ?_
    rw [← Category.assoc, eval_mulOver]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd]
    rw [← Category.assoc, eval_oneOver, zero_add, leftUnitor_hom]
  mul_one := by
    refine G.ext_evalOver fun s x => ?_
    rw [← Category.assoc, eval_mulOver]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd]
    rw [← Category.assoc, eval_oneOver, add_zero, rightUnitor_hom]
  mul_assoc := by
    refine G.ext_evalOver fun s x => ?_
    simp only [← Category.assoc]
    rw [eval_mulOver, eval_mulOver]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd]
    simp only [← Category.assoc, eval_mulOver]
    simp [add_assoc]
  left_inv := by
    refine G.ext_evalOver fun s x => ?_
    rw [← Category.assoc, ← Category.assoc, eval_mulOver, eval_oneOver]
    simp [eval_invOver]
  right_inv := by
    refine G.ext_evalOver fun s x => ?_
    rw [← Category.assoc, ← Category.assoc, eval_mulOver, eval_oneOver]
    simp [eval_invOver]

instance overIsComm : IsCommMonObj G.over := by
  constructor
  refine G.ext_evalOver fun s x => ?_
  change G.evalOver s (x ≫ _ ≫ G.mulOver) = G.evalOver s (x ≫ G.mulOver)
  rw [← Category.assoc, eval_mulOver, eval_mulOver]
  simp [add_comm]

open MonObj

lemma evalOver_mul (f g : Over.mk s.hom ⟶ G.over) :
    G.evalOver s (f * g) = G.evalOver s f + G.evalOver s g := by
  change G.evalOver s (lift f g ≫ G.mulOver) = _
  simp [eval_mulOver]

lemma evalOver_one : G.evalOver s 1 = 0 := eval_oneOver _ _
lemma evalOver_inv (f : Over.mk s.hom ⟶ G.over) :
    G.evalOver s f⁻¹ = -(G.evalOver s f) := eval_invOver _ _

section Morphisms

variable {G H} {K : AGp S}

/-- Same algebraic map in the slice. -/
def Hom.asOver (f : G ⟶ H) : G.over ⟶ H.over := Over.homMk _ f.alg.over

lemma asOver_left (f : G ⟶ H) : f.asOver.left = f.alg.hom := rfl

lemma evalOver_asOver (f : G ⟶ H) (x : Over.mk s.hom ⟶ G.over) :
    H.evalOver s (x ≫ f.asOver) = f.pt s (G.evalOver s x) :=
  pt.ext (alg_val f (G.evalOver s x))

instance (f : G ⟶ H) : IsMonHom f.asOver where
  one_hom := by
    exact Over.OverMorphism.ext (congrArg SFT.Hom.hom (comm_alg_zeroHom f))
  mul_hom := by
    change G.mulOver ≫ _ = _ ≫ H.mulOver
    refine H.ext_evalOver fun s x => ?_
    simp only [← Category.assoc, evalOver_asOver, eval_mulOver, map_add]
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd]
    simp only [← Category.assoc, evalOver_asOver]

lemma asOver_injective : Function.Injective (Hom.asOver : (G ⟶ H) → _) :=
  fun _ _ h => alg_injective (SFT.Hom.ext (congrArg (·.left) h))

lemma asOver_id : (𝟙 G : G ⟶ G).asOver = 𝟙 _ := by
  ext1
  exact congrArg SFT.Hom.hom id_alg

lemma asOver_comp (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).asOver = f.asOver ≫ g.asOver := by
  ext1
  exact congrArg SFT.Hom.hom (comp_alg ..)

lemma asOver_add (f g : G ⟶ H) : (f + g).asOver = f.asOver * g.asOver := by
  refine H.ext_evalOver fun s x => ?_
  rw [evalOver_asOver, comp_mul, evalOver_mul, evalOver_asOver, evalOver_asOver]
  rfl

lemma exists_asOver (f : G.over ⟶ H.over) [IsMonHom f] :
    ∃ g : G ⟶ H, g.asOver = f := by
  let F : G.alg ⟶ H.alg := ⟨_, f.w⟩
  have h : IsAdditive G H F := by
    intro R _ s x y
    obtain ⟨x, rfl⟩ := (G.evalOver s).surjective x
    obtain ⟨y, rfl⟩ := (G.evalOver s).surjective y
    rw [← evalOver_mul]
    change H.evalOver s ((x * y) ≫ f) = _
    rw [MonObj.mul_comp, evalOver_mul]
    rfl
  refine ⟨ofAlg _ _ _ h, ?_⟩
  ext1
  exact congrArg SFT.Hom.hom (ofAlg_alg ..)

/-- Exact correspondence of homomorphisms. For the ring structure
on endomorphisms see `asOver_add`, `asOver_comp`. -/
def overHomEquiv (G H : AGp S) :
    (G ⟶ H) ≃ { f : G.over ⟶ H.over // IsMonHom f } :=
  Equiv.ofBijective (fun g => ⟨g.asOver, inferInstance⟩)
    ⟨fun _ _ h => asOver_injective (congrArg Subtype.val h), fun ⟨f,_⟩ =>
      let ⟨g, h⟩ := exists_asOver f
      ⟨g, Subtype.ext h⟩⟩

lemma overHomEquiv_val (f : G ⟶ H) : (overHomEquiv G H f).val = f.asOver := rfl

end Morphisms

section Objects

variable (X : Over S) [IsSFT X.hom] [GrpObj X] [IsCommMonObj X]

def fromCommOverEquiv (X : Over S) (s : S.pt R) :
    X.hom.fiberPt s ≃ Additive (Over.mk s.hom ⟶ X) :=
  (evalOverRaw X s).symm.trans Additive.ofMul

/-- From a Mathlib group object. -/
def fromCommOver : AGp S where
  alg := ⟨_, X.hom⟩
  grp s := (fromCommOverEquiv X s).addCommGroup
  naturality := by
    intro R R' _ _ s s' φ h x y
    let f : Over.mk s'.hom ⟶ Over.mk s.hom := Over.homMk (Sp.map φ) (congrArg Scheme.pt.hom h)
    obtain ⟨x, rfl⟩ := (evalOverRaw X s).surjective x
    obtain ⟨y, rfl⟩ := (evalOverRaw X s).surjective y
    exact congrArg (evalOverRaw X s') (MonObj.comp_mul f x y)

lemma over_fromCommOver : (fromCommOver X).over = X := rfl

lemma overGrp_fromCommOver : ((fromCommOver X).overGrp : GrpObj X) = ‹GrpObj X› := by
  apply GrpObj.ext
  apply MonObj.ext
  change (fromCommOver X).mulOver = μ[X]
  refine (fromCommOver X).ext_evalOver fun s x => ?_
  rw [eval_mulOver]
  rw [MonObj.mul_eq_mul]
  let y : Over.mk s.hom ⟶ X ⊗ X := x
  exact congrArg ((fromCommOver X).evalOver s) (comp_mul y (fst X X) (snd X X)).symm

instance : IsSFT G.over.hom := G.alg.sft

lemma fromCommOver_over : fromCommOver G.over = G := by
  have lem (Y : SFT S) (a b h k)
      (e : ∀ (R : Type) [CommRing R] (s : S.pt R), @a R _ s = @b R _ s) :
      AGp.mk Y a h = AGp.mk Y b k := by
    obtain rfl : @a = @b := by funext _ _ _; apply e
    rfl
  refine lem G.alg (fromCommOver G.over).grp G.grp
    (fromCommOver G.over).naturality G.naturality ?_
  intro R _ s
  apply AddCommGroup.ext
  funext x y
  obtain ⟨x, rfl⟩ := (evalOverRaw G.over s).surjective x
  obtain ⟨y, rfl⟩ := (evalOverRaw G.over s).surjective y
  exact G.evalOver_mul x y

end Objects

lemma isSeparated_of_over_field {k : Type} [Field k] (X : Over (Sp k)) [GrpObj X] :
    IsSeparated X.hom := by
  have sq : IsPullback (toUnit X) (lift (𝟙 X) (𝟙 X)) η[X] (fst X X / snd X X) := by
    apply IsPullback.mk'
    · rw [GrpObj.comp_div, lift_fst, lift_snd, div_self']
      rfl
    · intro T a b _ h
      simpa using congrArg (· ≫ fst _ _) h
    · intro T a b h
      obtain rfl : a = toUnit T := Subsingleton.elim ..
      have e : b ≫ fst X X = b ≫ snd X X := div_eq_one.mp (by rw [← GrpObj.comp_div, ← h]; rfl)
      refine ⟨_, ?_, show (b ≫ fst X X) ≫ _ = b from ?_⟩
      · exact Subsingleton.elim ..
      · apply CartesianMonoidalCategory.hom_ext <;> simp [e]
  constructor
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (sq.map (Over.forget _)) (inferInstanceAs (IsClosedImmersion η[X].left))

lemma isSFT_of_over_field {k : Type} [Field k] (X : Over (Sp k)) [GrpObj X]
    [QuasiCompact X.hom] [LocallyOfFiniteType X.hom] : IsSFT X.hom where
  toIsSeparated := isSeparated_of_over_field X

end OAI.NumberTheory.Transcendence.AGp
