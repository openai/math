module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Graded

/-! # Quotient cell equivariance from gauges on a refinement of the arrows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X Y : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

/-- A cover of the arrows by matrix representatives on two chosen lattices. -/
structure Passport (L M : s.Lat) (f : Y ⟶ X) (H : GD Y) where
  rep {A : CommAlgCat.{0} k} [PerfectRing A p] : H.arr A → MatUnit n (Ghost p A) → Prop
  cover {A : CommAlgCat.{0} k} [PerfectRing A p] (a : H.arr A) : ∃ g, rep a g
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] {a b : H.arr A} (h) {g k} :
    rep a g → rep b k → rep (H.comp a b h) (k*g)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) {a : H.arr A} {g} :
    rep a g → rep (H.arr.map φ a) (MatUnit.map (Ghost.map φ.hom.toRingHom) g)
  top {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : Y A} {a} {g} :
    H.Edge a x y → rep a g → (L.atPt (f.app x)).gauge g = L.atPt (f.app y)
  bot {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : Y A} {a} {g} :
    H.Edge a x y → rep a g → (M.atPt (f.app x)).gauge g = M.atPt (f.app y)
  agree {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : Y A} {a} {g k} :
    H.Edge a x y → rep a g → rep a k → ∀ v ∈ (L.atPt (f.app x)).sub,
      MatUnit.aut g v - MatUnit.aut k v ∈ (M.atPt (f.app y)).sub

variable {L M : s.Lat} {f : Y ⟶ X} {H : GD Y} (P : Passport L M f H)
    {x y : X A} {g : MatUnit n (Ghost p A)}

lemma at_map (e : (L.atPt x).gauge g = L.atPt y) :
    (Move.ofAut (MatUnit.aut g)).act (L.atPt x) = L.atPt y := by
  rw [Move.ofAut_act]
  exact e

lemma gmem (e : (L.atPt x).gauge g = L.atPt y) (v : (L.atPt x).sub) :
    MatUnit.aut g v.val ∈ (L.atPt y).sub := by
  rw [← Move.ofAut_vec]
  exact ((Move.ofAut _).restrict (at_map e).le v).2

variable (h : M ≤ L)
variable [PerfectRing k p] [PerfectLocal p X]

section
variable (el : (L.atPt x).gauge g = L.atPt y)
    (em : (M.atPt x).gauge g = M.atPt y)

def across : (L.cell M h).obj x →ₗ[A] (L.cell M h).obj y :=
  (L.quotEquiv M h y).toLinearMap.comp
    (((Move.ofAut _).quotMap (at_map el).le (at_map em).le).comp
      (L.quotEquiv M h x).symm.toLinearMap)

lemma across_bij : Function.Bijective (across h el em) :=
  (L.quotEquiv M h y).bijective.comp <|
    (IsBC.bijective_iff.mp ((Move.ofAut _).isBC_quotMap (h _) (at_map el)
      (at_map em))).comp (L.quotEquiv M h x).symm.bijective

lemma across_proj (v : (L.atPt x).sub) :
    across h el em (L.proj M h x v) =
      L.proj M h y ⟨MatUnit.aut g v.val,gmem el v⟩ := by
  rw [show (⟨_,gmem el v⟩ : (L.atPt y).sub) = (Move.ofAut _).restrict (at_map el).le v from
    Subtype.ext (Move.ofAut_vec ..).symm]
  simp [proj_apply,across,Move.quotMap_quot]
end

namespace Passport

variable {b c : Y A} {a : H.arr A}

def lift (e : H.Edge a b c) : (L.cell M h).obj (f.app b) →ₗ[A] (L.cell M h).obj (f.app c) :=
  across h (P.top e (P.cover a).choose_spec) (P.bot e (P.cover a).choose_spec)

lemma lift_proj (e : H.Edge a b c) (r : P.rep a g)
    (v : (L.atPt (f.app b)).sub) :
    P.lift h e (L.proj M h (f.app b) v) =
      L.proj M h (f.app c) ⟨_, gmem (P.top e r) v⟩ := by
  rw [lift,across_proj, ← sub_eq_zero, ← _root_.map_sub]
  exact L.proj_zero M h _ (P.agree e (P.cover a).choose_spec r v v.2)

lemma lift_comp {d : Y A} {t : H.arr A} (e : H.Edge a b c) (e' : H.Edge t c d)
    (m : (L.cell M h).obj (f.app b)) :
    P.lift h (e.comp e') m = P.lift h e' (P.lift h e m) := by
  obtain ⟨_,rfl⟩ := L.surj_proj M h _ m
  obtain ⟨g,r⟩ := P.cover a
  obtain ⟨k,u⟩ := P.cover t
  rw [P.lift_proj h _ (P.comp _ r u), P.lift_proj h e r, P.lift_proj h _ u]
  apply congrArg
  apply Subtype.ext
  dsimp
  rw [map_mul]
  rfl

lemma lift_map (φ : A ⟶ B) {b' c' : Y B}
    (eb : X.map φ (f.app b) = f.app b') (ec : X.map φ (f.app c) = f.app c')
    (e : H.Edge a b c) (e' : H.Edge (H.arr.map φ a) b' c') (m) :
    (L.cell M h).map φ ec (P.lift h e m) =
      P.lift h e' ((L.cell M h).map φ eb m) := by
  obtain ⟨v,rfl⟩ := L.surj_proj M h _ m
  obtain ⟨g,r⟩ := P.cover a
  rw [P.lift_proj h _ r,map_proj,map_proj,P.lift_proj h _ (P.map φ r)]
  apply congrArg
  apply Subtype.ext
  funext i
  rw [base_val]
  exact congrFun (MatUnit.aut_map _ g v.val).symm i

def onPerfect : EQC.OnPerfect p H ((QC.pull f).obj (L.cell M h)) where
  act := P.lift h
  bij _ := across_bij ..
  comp e i m := (P.lift_comp h e i m).symm
  map_act φ e e' _ _ ha m := by
    cases ha
    exact P.lift_map h φ _ _ e e' m

variable [PerfectLocal p Y] [PerfectLocal p H.arr]

@[instance_reducible]
def descend : EQC H := (P.onPerfect h).extend

lemma act_proj (e : H.Edge a b c) (r : P.rep a g)
    (v : (L.atPt (f.app b)).sub) :
    (P.descend h).act e (L.proj M h (f.app b) v) =
      L.proj M h (f.app c) ⟨_, gmem (P.top e r) v⟩ :=
  (DFunLike.congr_fun ((P.onPerfect h).extend_act e) _).trans
    (P.lift_proj h e r v)

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Passport
