module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle

/-! # Comparison maps on quotients using an integer scalar -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {L M L' M' : s.Lat} {z : ℕ}

def Number (L : s.Lat) (z : ℕ) (L' : s.Lat) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A)
    ⦃v⦄, v ∈ (L.atPt x).sub → z • v ∈ (L'.atPt x).sub

namespace Number

def app (a : Number L z L') (x : X A) :
    (L.atPt x).sub →ₗ[WittVector p A] (L'.atPt x).sub where
  toFun v := ⟨_, a x v.2⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' _ _ := Subtype.ext (smul_comm ..)

lemma base_app (a : Number L z L') {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y)
    (v : (L.atPt x).sub) :
    L'.base φ e (a.app x v) = a.app y (L.base φ e v) := by
  apply Subtype.ext
  funext i
  change _ = z • (L.base φ e v).val i
  rw [base_val, base_val]
  exact map_nsmul _ _ _

lemma changeBasis_app (a : Number L z L') {x y : X A} {g} (e : G.Edge g x y)
    (v : (L.atPt x).sub) :
    L'.changeBasis e (a.app x v) = a.app y (L.changeBasis e v) := by
  apply Subtype.ext
  change _ = z • (L.changeBasis e v).val
  rw [changeBasis_val, changeBasis_val]
  exact map_nsmul _ _ _

def pre {E : EQC G} (a : Number L z L') (r : L'.Rule E) : L.Rule E where
  app x := (r.app x).comp (a.app x)
  map φ e v := (r.map φ e _).trans (congrArg _ (a.base_app φ e v))
  act e v := (r.act e _).trans (congrArg _ (a.changeBasis_app e v))

end Number

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

def numberMap (h : M ≤ L) (h' : M' ≤ L')
    (a : Number L z L') (b : Number M z M') :
    L.quot M h ⟶ L'.quot M' h' :=
  L.desc M h (a.pre (L'.projRule M' h')) fun _ _ x v hv =>
    L'.proj_zero M' h' (a.app x v) (b x hv)

lemma numberMap_proj (h : M ≤ L) (h' : M' ≤ L')
    (a : Number L z L') (b : Number M z M')
    (x : X A) (v : (L.atPt x).sub) :
    (numberMap h h' a b).hom.app x (L.proj M h x v) =
      L'.proj M' h' x (a.app x v) :=
  L.desc_proj M h _ _ x v

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
