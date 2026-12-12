module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Coords
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Simple 1-motives and extensions
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H : AGp S}
variable {k : Type} [Field k] {A : AGp (Sp k)}

lemma abVar_trivial (S : Scheme.{0}) : (trivialGp S).AbVar where
  smooth := by change Smooth (𝟙 S); infer_instance
  geo := by
    change GeometricallyConnected (𝟙 S)
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
    rw [(Limits.pullback.snd (𝟙 S) x).homeomorph.connectedSpace_iff]
    infer_instance
  projective := by change IsProjective (𝟙 S); infer_instance

lemma extension_id_zero (G : AGp S) : Extension (𝟙 G) (0 : G ⟶ trivialGp S) where
  inj _ := Function.injective_id
  exact _ x := ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩
  surj _ _ := ⟨0,Subsingleton.elim ..⟩

lemma extension_zero_id (G : AGp S) : Extension (0 : trivialGp S ⟶ G) (𝟙 G) where
  inj _ _ _ _ := Subsingleton.elim ..
  exact _ _ := ⟨fun h => ⟨0,h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  surj _ := Function.surjective_id

def AbVar.semiData (h : G.AbVar) : G.SemiData where
  A := G
  T := trivialGp S
  i := 0
  p := 𝟙 G
  av := h
  torus := isTorus_trivial S
  seq := extension_zero_id G

def IsTorus.semiData (h : G.IsTorus) : G.SemiData where
  A := trivialGp S
  T := G
  i := 𝟙 G
  p := 0
  av := abVar_trivial S
  torus := h
  seq := extension_id_zero G

lemma SemiData.semi (h : G.SemiData) : G.Semi := ⟨h⟩
lemma AbVar.semi (h : G.AbVar) : G.Semi := h.semiData.semi
lemma IsTorus.semi (h : G.IsTorus) : G.Semi := h.semiData.semi

/-- Purely negative part of a 1-motive. -/
@[implicit_reducible] def SemiData.motive (h : A.SemiData) : OneMotive k where
  G := A
  semi := h
  r := 0
  u := 0

instance (h : A.SemiData) : Subsingleton h.motive.Y :=
  inferInstanceAs (Subsingleton (Fin 0 → ℤ))

/-- The weight -1 motive. -/
abbrev AbVar.motive (h : A.AbVar) : OneMotive k :=
  h.semiData.motive

lemma extension_inl_snd (G H : AGp S) : Extension (inl G H) (snd G H) where
  inj s _ _ e := by simpa using congrArg ((fst G H).pt s) e
  exact s x := by
    constructor
    · intro h
      exact ⟨(fst G H).pt s x, prod_pt_ext (by simp) (by simp [h])⟩
    · rintro ⟨_,rfl⟩; simp
  surj _ x := ⟨pairPt 0 x,by simp⟩

lemma extension_inr_fst (G H : AGp S) : Extension (inr G H) (fst G H) where
  inj s _ _ e := by simpa using congrArg ((snd G H).pt s) e
  exact s x := by
    constructor
    · intro h
      exact ⟨(snd G H).pt s x, prod_pt_ext (by simp [h]) (by simp)⟩
    · rintro ⟨_,rfl⟩; simp
  surj _ x := ⟨pairPt x 0,by simp⟩

@[implicit_reducible] def nullExt (G : AGp S) : G.VecExt where
  total := G
  ker := trivialGp S
  i := 0
  p := 𝟙 G
  vector := isVector_trivial S
  seq := extension_zero_id G

@[implicit_reducible] def splitExt (G : AGp S) {V : AGp S} (hV : V.IsVector) : G.VecExt where
  total := G.prod V
  ker := V
  i := inr G V
  p := fst G V
  vector := hV
  seq := extension_inr_fst G V

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive

open AGp

variable {k : Type} [Field k] (M : OneMotive k)

/-- Keep the semi-abelian part only. -/
abbrev negative := M.semi.motive

@[implicit_reducible] def nullExt : M.VecExt where
  toVecExt := M.G.nullExt
  u := M.u
  projects _ := rfl

@[implicit_reducible] def splitExt {V : AGp (Sp k)} (hV : V.IsVector)
    (b : M.Y →+ V.ratPt) : M.VecExt where
  toVecExt := M.G.splitExt hV
  u := AddMonoidHom.mk' (fun y => pairPt (M.u y) (b y)) (by
    intro _ _; simp only [map_add, pairPt_add])
  projects y := fst_pairPt _ (b y)

section Negative
variable [Subsingleton M.Y]

@[implicit_reducible] def ofVecExt (E : M.G.VecExt) : M.VecExt where
  toVecExt := E
  u := 0
  projects y := by obtain rfl : y = 0 := Subsingleton.elim ..; simp

variable {M}

lemma universal_iff (E : M.VecExt) :
    E.Universal ↔ E.toVecExt.Universal := by
  have eq (E' : M.VecExt) (f : E.total ⟶ E'.total) (y : M.Y) :
      f.pt _ (E.u y) = E'.u y := by obtain rfl : y = 0 := Subsingleton.elim ..; simp
  unfold VecExt.Universal
  simp only [eq, implies_true, and_true]
  exact ⟨fun h E' => h (M.ofVecExt E'), fun h E' => h E'.toVecExt⟩

lemma ofVecExt_universal (E : M.G.VecExt) :
    (M.ofVecExt E).Universal ↔ E.Universal :=
  universal_iff _

end Negative
end OAI.NumberTheory.Transcendence.OneMotive
