module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Settlement

/-!
# Invariance under replacing vertices or edges by identical germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}] (P : Port K T)

/-- At keys: all edges (not only horizontals). -/
abbrev Route (a b : P.V) := P.bill.seeds.edge (P.key a) (P.key b)

/-- This covers all vertices. -/
theorem surjective_key : Function.Surjective P.key :=
  fun ⟨a,_⟩ => ⟨a,Prod.ext rfl (Subsingleton.elim (α:=Idle) ..)⟩

abbrev branch {a b} (f : P.Route a b) : P.Shot a b := P.bill.grove.shoot _ f

abbrev enact (m : Seal.Mode) {a b} (f : P.Route a b) :=
  (P.A.gen m).map (i := P.key a) (j := P.key b) f

structure Impervious : Prop where
  agree (m) {a b} (f g : P.Route a b) :
    P.Same (P.branch f) (P.branch g) → P.enact m f = P.enact m g
  id (m) {a} (f : P.Route a a) :
    P.branch f = Shoot.id _ _ → P.enact m f = 𝟙 _
  comp (m) {a b c} (f : P.Route a b) (g : P.Route b c) (z : P.Route a c) :
    P.Same (P.branch z) ((P.branch f).seq (P.branch g)) →
      P.enact m z = P.enact m f ≫ P.enact m g

lemma coherent_any : P.H.Coherent :=
  .of_forall fun _ => Guard.coherent_any

lemma legal_route {a b} (f : P.Route a b) : P.H.Legal (P.branch f) := by
  cases f with
  | horizontal e => exact e.legal
  | vertical => exact Hedge.legal_id P.coherent_any _

theorem impervious_prod [CastLaw] [CanvasLaw] {k}
    (h : P.bill.Production P.F.cone k) : P.Impervious := by
  have same (m) {a b} (f g : P.Route a b)
      (e : P.Same (P.branch f) (P.branch g)) : P.enact m f = P.enact m g :=
    h.map_eq m f g fun _ _ _ => agree e _
  refine ⟨same,?_,?_⟩
  · intro m a f e
    let t := h.tender m
    exact t.eq (t.stroke f) t.id (by change (P.branch f).Same _ _; rw [e]; exact .refl ..)
  · intro m a b c f g z e
    let w := P.horizon (a:=a) (b:=c) ⟨_,(P.legal_route f).seq P.coherent_any (P.legal_route g)⟩
    let t := h.tender m
    refine (same m z w e).trans ?_
    exact t.eq (t.stroke w) (t.seq (t.stroke f) (t.stroke g)) (.refl ..)

abbrev InYear (i) := Atom (P.M.N i) Grade

open Classical in
/-- Transport identity between equal atoms; zero between unequal atoms. -/
def splice (i) (x y : P.InYear i) : Ent (P.M.R i) (P.M.bench i).A x y :=
  if e : x = y then (by subst y; exact Ent.id _ _ x) else 0

omit [Serre.Available] in
lemma splice_self {i} (x : P.InYear i) : P.splice i x x = Ent.id _ _ x := by
  unfold splice; rw [dite_eq_left rfl]

omit [Serre.Available] in
lemma splice_seq {i} {x y z : P.InYear i} (h : x = y) (g : y = z) :
    P.splice i x z = (P.splice i x y).seq (P.splice i y z) := by
  subst x; subst z
  rw [splice_self,Ent.id_seq]

lemma supported_splice {i} {x y : P.InYear i} (h : x = y) :
    (P.M.bench i).s.Supports (P.H.region i) (P.splice i x y).arr := by
  subst y
  rw [splice_self]
  exact (Guard.coherent_ofRegion P.H.region).identity x

/-- Vertex germ agreement. We don't need a separate hypothesis of
declared nominal width agreement. -/
def Echo (a b : P.V) : Prop :=
  ∀ᶠ i in P.U.f, a.val.w i = b.val.w i ∧ a.val.aux i = b.val.aux i

variable {P} {a b c : P.V}

lemma Echo.atom (e : P.Echo a b) : ∀ᶠ i in P.U.f, a.val.atom i = b.val.atom i :=
  e.mono fun _ h => by unfold Grain.atom; rw [h.1,h.2]

lemma Echo.refl (a : P.V) : P.Echo a a := .of_forall fun _ => ⟨rfl,rfl⟩

lemma Echo.symm (e : P.Echo a b) : P.Echo b a :=
  e.mono fun _ h => ⟨h.1.symm, h.2.symm⟩

lemma Echo.trans (e : P.Echo a b) (e' : P.Echo b c) : P.Echo a c :=
  (e.and e').mono fun _ h => ⟨h.1.1.trans h.2.1, h.1.2.trans h.2.2⟩

/-- Horizontal edge for vertex germ agreement. -/
def Echo.memo (e : P.Echo a b) : P.Old a b where
  shoot i := P.splice i (a.val.atom i) (b.val.atom i)
  legal := {
    width := e.mono fun _ h => by unfold Grain.year; rw [h.1]
    supports := e.atom.mono fun _ h => P.supported_splice h
    accepts := .of_forall fun _ => trivial
  }

abbrev Echo.bridge (e : P.Echo a b) (m : Seal.Mode) :=
  P.enact m (P.horizon e.memo)

namespace Impervious

variable (h : P.Impervious)
include h

lemma bridge_refl (a : P.V) (m) : (Echo.refl a).bridge m = 𝟙 _ :=
  h.id _ _ (Shoot.ext fun _ => P.splice_self _)

lemma bridge_trans (e : P.Echo a b) (e' : P.Echo b c) (m) :
    (e.trans e').bridge m = e.bridge m ≫ e'.bridge m := by
  apply h.comp
  have r : (e.trans e').memo.shoot.Same P.U (e.memo.shoot.seq e'.memo.shoot) :=
    (e.atom.and e'.atom).mono fun _ he => P.splice_seq he.1 he.2
  exact r.mono fun _ he => congrArg (fun x => (P.v.lamp _).eye.map x.arr) he

theorem bridge_iso (e : P.Echo a b) (m) : IsIso (e.bridge m) :=
  ⟨e.symm.bridge m,
    (h.bridge_trans ..).symm.trans (h.bridge_refl _ _),
    (h.bridge_trans ..).symm.trans (h.bridge_refl _ _)⟩

theorem enact_eq_bridge (e : P.Echo a b) (m) (f : P.Route a b)
    (same : P.Same (P.branch f) e.memo.shoot) :
    P.enact m f = e.bridge m :=
  h.agree _ _ _ same

theorem bridge_naturality {d : P.V} (e : P.Echo a b) (e' : P.Echo c d) (m)
    (f : P.Route a c) (g : P.Route b d)
    (same : P.Same ((P.branch f).seq e'.memo.shoot) (e.memo.shoot.seq (P.branch g))) :
    P.enact m f ≫ e'.bridge m = e.bridge m ≫ P.enact m g :=
  let w : P.Route a d := P.horizon ⟨_,(P.legal_route f).seq P.coherent_any e'.memo.legal⟩
  (h.comp m f (P.horizon e'.memo) w (.of_forall fun _ => rfl)).symm.trans
    (h.comp _ (P.horizon e.memo) g w same)

end Impervious

/-- For direct mode, even bonus edges of this germ agree in any
accounted extension. -/
theorem Extension.Accounted.bonus_eq_bridge {x : P.Extension} (h : x.Accounted)
    (e : P.Echo a b) (f : P.Edge a b) (same : P.Same f.shoot e.memo.shoot) :
    x.bonus f = e.bridge .direct := by
  obtain ⟨g,shoot⟩ := h.enlarge e.memo
  exact (h.agree f g (shoot.symm ▸ same)).trans (h.old _ _ shoot)

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
