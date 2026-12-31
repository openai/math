module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight

/-!
# Inflation

Maps of layers are determined by the special map (and ramification),
and every special map spreads to a layer map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} [ScanAPI R] {S : Shape R} {O P : Layer S} {A : R.Alg}

namespace Layer

/-- Read the special-fibre information of a point. -/
def dew (h : O.Valid) : O.space A ≃ O.reed.Wet A :=
  have : IsIso O.recover.map := ScanAPI.recover h
  (Equiv.ofBijective O.recover.map.app ((Space.isIso_iff_bijective _).mp this A)).trans
    O.reed.wet

lemma dew_apply (h : O.Valid) (x : O.space A) :
    dew h x = (Reed.Map.refl O.reed).catchment 1 x :=
  Reed.Map.map_wet ..

lemma dew_t (h : O.Valid) (x : O.space A) :
    (dew h x).t = O.t.app x := by
  rw [dew_apply]; exact R.ram_one _

lemma dew_x (h : O.Valid) (x : O.space A) :
    (dew h x).x = O.base.app x := by
  rw [dew_apply]; exact S.forget_refl _

lemma dew_y (h : O.Valid) (x : O.space A) {B : R.Alg}
    (φ : A ⟶ B) (e) :
    ((dew h x).y φ e).val = O.space.map φ x :=
  congrArg Subtype.val (O.reed.y_congr (dew_apply h x)
    (h' := by rwa [← dew_apply h]))


lemma dew_map (h : O.Valid) (x : O.space A) {B : R.Alg} (φ : A ⟶ B) :
    dew h (O.space.map φ x) = (dew h x).map φ := by
  rw [dew_apply,dew_apply]
  exact Reed.Map.catchment_map ..

lemma dew_lift (h : O.Valid) (x : O.space A) (q a) ha hq :
    dew h (O.lift q a x ha hq) =
      Reed.Wet.lift q a (dew h x) ha (by rwa [dew_t]) := by
  rw [dew_apply,Reed.Map.catchment_lift]
  have aux (u v : O.reed.Wet A) {b : S.Actor O.level A} {hb hu hv}
      (e : b = a) (eq : u = v) :
      Reed.Wet.lift q b u hb hu = Reed.Wet.lift q a v ha hv := by
    cases e; cases eq; rfl
  exact aux _ _ (Shape.Actor.lower_refl _) (dew_apply ..).symm

lemma eq_of_special (h : O.Valid) {x y : O.space A}
    (ht : O.t.app x = O.t.app y) (hb : O.base.app x = O.base.app y)
    (he : ∀ {B : R.Alg} (φ : A ⟶ B), R.line.map φ (O.t.app x) = (0 : R.Coord B) →
      O.space.map φ x = O.space.map φ y) :
    x = y := by
  apply (dew h).injective
  refine Reed.Wet.ext (by rw [dew_t,dew_t,ht]) (by rw [dew_x,dew_x,hb]) ?_
  intro B φ e _
  apply Subtype.ext
  rw [dew_y,dew_y]
  exact he _ (by rwa [← dew_t h x])

end Layer

namespace Reed.Map
variable (g : P.reed.Map O.reed) (h : O.Valid) (e : ℕ+)
open Layer

def inflate : P.Map O where
  e := e
  le := g.eqv.le
  map := {
    app x := (dew h).symm (g.catchment e x)
    naturality φ x := by
      apply (dew h).injective
      rw [dew_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply,g.catchment_map]
  }
  t x := by
    rw [← dew_t h]
    exact congrArg Reed.Wet.t ((dew h).apply_symm_apply (g.catchment e x))
  base x := by
    rw [← dew_x h]
    exact congrArg Reed.Wet.x ((dew h).apply_symm_apply (g.catchment e x))
  lift q a x ha hq := by
    apply (dew h).injective
    rw [dew_lift]
    refine ((dew h).apply_symm_apply (g.catchment e _)).trans ?_
    rw [g.catchment_lift]
    have aux (u v : O.reed.Wet _) {b hb hu hv} (eq : u = v) :
        Reed.Wet.lift q b u hb hu = Reed.Wet.lift q b v hb hv := by cases eq; rfl
    exact aux _ _ ((dew h).apply_symm_apply _).symm

omit [ScanAPI R] in
lemma ext {r s : Reed S} {f g : r.Map s} (e : f.f = g.f) : f = g := by
  cases f; cases g; cases e; rfl


lemma inflate_reed : (g.inflate h e).reed = g := by
  refine ext ?_
  ext A x : 2
  apply Subtype.ext
  let y := (g.inflate h e).sp.app x
  have he : dew h y.1 = g.catchment e x.1 := (dew h).apply_symm_apply _
  have hs : R.line.map (𝟙 A) (dew h y.1).t = (0 : R.Coord A) := by
    erw [Space.map_id,dew_t]; exact y.2
  change y.1 = _
  rw [← O.space.map_id y.1,← dew_y h y.1 (𝟙 _) hs,
    O.reed.y_congr he (h' := by rwa [← he])]
  exact congrArg (fun z => (g.f.app z).val) (Subtype.ext (P.space.map_id _))

lemma needs {D : Setting R} {p : Reading D P} {q : Reading D O}
    (hr : g.Reads p.scan q.scan) : (g.inflate h e).Reads p q := by
  change (g.inflate h e).reed.Reads p.scan q.scan
  rwa [inflate_reed]

end Reed.Map
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
