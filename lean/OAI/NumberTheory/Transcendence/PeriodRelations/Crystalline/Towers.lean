module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.FiniteComparison

/-!
# Towers of diagrams (with scalars mod p powers)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory

universe u v
variable {J : Type u} [Category.{v} J]

/-- Towers of coefficient panels. -/
structure Loom (J : Type u) [Category.{v} J] (p : ℕ) (R : Type) [CommRing R] where
  term (n : ℕ) : Panel.{_,_,0} J (Tr p R n)
  step (n : ℕ) : (term (n+1)).Map (term n)
  step_s (n) : (step n).scal = Tr.step p R n

variable {p : ℕ} {R S T V : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing V]

lemma Panel.Map.congr {P : Panel J R} {Q : Panel J S} {f g : P.Map Q}
    (h : f = g) (j) : f.app j = g.app j := h ▸ rfl

attribute [local irreducible] Inverse.Hom.total

namespace Loom

variable (A : Loom J p R) (B : Loom J p S)

def seq (j : J) : Cup.Seq R where
  slot n := ((A.term n).obj j).along (Tr.of p R n)
  step n := (A.step n).app j
  maps n := ((A.step n).ok j).along fun r => by rw [step_s]; exact Tr.step_of r

def resSeq {i j : J} (u : i ⟶ j) : (A.seq j).inv.Hom (A.seq i).inv where
  app n := (A.term n).res u
  comm n := ((A.step n).nat u).symm

/-- The resulting panel by derived limit, before taking cell cohomology. -/
def total : Panel J R where
  obj j := (A.seq j).limit
  res u := (A.resSeq u).total
  res_ok u := Cup.Seq.maps_map _ _ _ fun n => ((A.term n).res_ok u).along fun _ => rfl
  res_id i := by
    have : A.resSeq (𝟙 i) = Inverse.homId _ :=
      Inverse.Hom.ext (funext fun n => (A.term n).res_id _)
    rw [this, Inverse.total_homId]
    rfl
  res_comp u v := (Inverse.total_comp_eq fun n => ((A.term n).res_comp u v).symm).symm

def proj (n : ℕ) : A.total.Map (A.term n) where
  scal := Tr.of p R n
  app j := (A.seq j).proj n
  ok j := by
    have h := (A.seq j).maps_proj n
    exact ⟨h.semi, h.one, h.prod⟩
  nat u := ((A.resSeq u).proj_total n).symm

structure Map where
  scal : R →+* S
  app (n : ℕ) : (A.term n).Map (B.term n)
  app_s (n) : (app n).scal = Tr.map p scal n
  comm (n) : (B.step n).comp (app (n+1)) = (app n).comp (A.step n)

variable {A B} {C : Loom J p T} {D : Loom J p V}

namespace Map

def seq (f : A.Map B) (j) : (A.seq j).inv.Hom (B.seq j).inv where
  app n := (f.app n).app j
  comm n := Panel.Map.congr (f.comm n) j

def total (f : A.Map B) : A.total.Map B.total where
  scal := f.scal
  app j := (f.seq j).total
  ok j := Cup.Seq.maps_map _ _ (f.seq j) fun n =>
    ((f.app n).ok j).along fun r => by rw [app_s]; exact Tr.map_of _ r
  nat u := Inverse.total_square fun n => (f.app n).nat u

lemma proj (f : A.Map B) (n) :
    (B.proj n).comp f.total = (f.app n).comp (A.proj n) :=
  Panel.Map.ext (show (Tr.of p S n).comp _ = (f.app n).scal.comp _ by
    rw [app_s]; exact RingHom.ext fun _ => (Tr.map_of ..).symm)
    (fun j => (f.seq j).proj_total _)

lemma comp {f : A.Map B} {g : B.Map C} {h : A.Map C}
    (s : g.scal.comp f.scal = h.scal)
    (e : ∀ n, (g.app n).comp (f.app n) = h.app n) :
    g.total.comp f.total = h.total :=
  Panel.Map.ext s fun j => Inverse.total_comp_eq (fun n => Panel.Map.congr (e n) j)

lemma square {f : A.Map B} {g : B.Map C} {f' : A.Map D} {g' : D.Map C}
    (s : g.scal.comp f.scal = g'.scal.comp f'.scal)
    (e : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp (f'.app n)) :
    g.total.comp f.total = g'.total.comp f'.total :=
  Panel.Map.ext s fun j => Inverse.total_square (fun n => Panel.Map.congr (e n) j)

lemma qiso (f : A.Map B) (j) (h : ∀ n, ((f.app n).app j).Qiso) :
    (f.total.app j).Qiso :=
  (f.seq j).qiso h

end Map

variable (B)
structure Cone (P : Panel J R) where
  scal : R →+* S
  app (n : ℕ) : P.Map (B.term n)
  app_s (n) : (app n).scal = (Tr.of p S n).comp scal
  comm (n) : (B.step n).comp (app (n+1)) = app n

namespace Cone

variable {B} {P : Panel J R} {Q : Panel J V}

def seq (f : B.Cone P) (j) : Inverse.Cone (P.obj j).cx (B.seq j).inv where
  app n := (f.app n).app j
  comm n := Panel.Map.congr (f.comm n) j

def total (f : B.Cone P) : P.Map B.total where
  scal := f.scal
  app j := (f.seq j).total
  ok j := Cup.Seq.maps_lift _ _ (f.seq j) fun n => by
    have h := (f.app n).ok j
    rw [f.app_s] at h
    exact ⟨h.semi, h.one, h.prod⟩
  nat u := Inverse.Cone.square fun n => (f.app n).nat u

lemma proj (f : B.Cone P) (n) : (B.proj n).comp f.total = f.app n :=
  Panel.Map.ext (f.app_s n).symm fun j => (f.seq j).proj_total _

lemma square {f : B.Cone P} {g : B.Map C} {f' : P.Map Q} {g' : C.Cone Q}
    (s : g.scal.comp f.scal = g'.scal.comp f'.scal)
    (e : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp f') :
    g.total.comp f.total = g'.total.comp f' :=
  Panel.Map.ext s fun j => Inverse.Cone.square (fun n => Panel.Map.congr (e n) j)

end Cone

end Loom

def Panel.id (P : Panel J R) : P.Map P where
  scal := .id _
  app _ := .id _
  ok _ := Cup.maps_id _
  nat _ := by rw [Cx.Hom.id_comp, Cx.Hom.comp_id]

lemma Panel.id_value (P : Panel J R) : P.id.value = P.packet.id :=
  Panel.Map.value_id rfl (fun _ => rfl)

lemma Panel.Map.comp_id {P : Panel J R} {Q : Panel J S} (f : P.Map Q) :
    f.comp P.id = f :=
  ext (RingHom.comp_id _) (fun _ => Cx.Hom.comp_id _)

lemma Panel.Map.id_comp {P : Panel J R} {Q : Panel J S} (f : P.Map Q) :
    Q.id.comp f = f :=
  ext (RingHom.id_comp _) (fun _ => Cx.Hom.id_comp _)

lemma Panel.Map.comp_assoc {P : Panel J R} {Q : Panel J S} {X : Panel J T} {Y : Panel J V}
    (h : X.Map Y) (g : Q.Map X) (f : P.Map Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma Panel.Map.square {P : Panel J R} {Q : Panel J S} {X : Panel J T} {Y : Panel J V}
    {f : P.Map Q} {g : Q.Map X} {a : P.Map Y} {b : Y.Map X}
    (e : g.comp f = b.comp a) :
    g.value.comp f.value = b.value.comp a.value := by rw [value_comp, value_comp, e]

attribute [local irreducible] CxSh.Arrow.rg TraySh.U TraySh.U.map

abbrev cRG {s : Site} {t : Site} {X : CDGASh s} {Y : CDGASh t}
    (f : X.Arrow Y) := f.cx.rg

abbrev trRG {s : Site} {t : Site} {X : TraySh s} {Y : TraySh t}
    (f : X.Arrow Y) := cRG f.cdga

section

variable {s : Site} {t : Site} {u : Site} {v : Site}

lemma cRG_comp {X : CDGASh s} {Y : CDGASh t} {Z : CDGASh u}
    (f : X.Arrow Y) (g : Y.Arrow Z) :
    (cRG g).comp (cRG f) = cRG (g.comp f) :=
  by unfold cRG; rw [CDGASh.Arrow.comp_cx, CxSh.Arrow.rg_comp]

lemma cRG_square {X : CDGASh s} {Y : CDGASh t} {Z : CDGASh u} {B : CDGASh v}
    {f : X.Arrow Y} {g : Y.Arrow Z} {a : X.Arrow B} {b : B.Arrow Z}
    (e : g.comp f = b.comp a) :
    (cRG g).comp (cRG f) = (cRG b).comp (cRG a) := by rw [cRG_comp, cRG_comp, e]

lemma trRG_id {X : TraySh s} {f : X.Arrow X} (e : f = .id _) :
    trRG f = .id _ := by
  unfold trRG cRG
  rw [e, TraySh.Arrow.id_cdga, CDGASh.Arrow.id_cx, CxSh.Arrow.rg_id]

lemma trRG_comp {X : TraySh s} {Y : TraySh t} {Z : TraySh u}
    {f : X.Arrow Y} {g : Y.Arrow Z} {r : X.Arrow Z} (e : g.comp f = r) :
    (trRG g).comp (trRG f) = trRG r := by
  unfold trRG; rw [cRG_comp, ← TraySh.Arrow.comp_cdga, e]

lemma trRG_square {X : TraySh s} {Y : TraySh t} {Z : TraySh u} {B : TraySh v}
    {f : X.Arrow Y} {g : Y.Arrow Z} {a : X.Arrow B} {b : B.Arrow Z}
    (e : g.comp f = b.comp a) :
    (trRG g).comp (trRG f) = (trRG b).comp (trRG a) :=
  (trRG_comp e).trans (trRG_comp rfl).symm

end

variable [Fact p.Prime] {k l m l' : Type} [CommRing k] [CommRing l] [CommRing m] [CommRing l']

namespace Base

def term (a : Base p R k) (h : IsNilpotent (p : R)) (X : Diagram J k) :
    Panel J R where
  obj i := Cup.rg (a.coeff h (X.obj i))
  res u := trRG (a.id.trMap h h (.ofHom (X.map u))).arrow
  res_ok u := Cup.maps_rg (a.id.trCoeff _ _ _)
  res_id i := trRG_id (Arrow.trId _ rfl (by simp))
  res_comp u v := (trRG_comp (Arrow.trComp _ _ _ rfl (by simp))).symm

variable {a : Base p R k} {b : Base p S l} {c : Base p T m}
  {X : Diagram J k} {Y : Diagram J l} {Z : Diagram J m}

namespace Arrow

variable (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S))

def term (α : Arrow a b) (f : DAcross α.res Y X) :
    (a.term h X).Map (b.term i Y) where
  scal := α.scal
  app j := trRG (α.trMap h i (f.app j)).arrow
  ok _ := Cup.maps_rg (α.trCoeff _ _ _)
  nat u := trRG_square (trSquare _ _ _ _ rfl (by simpa using f.naturality u))

lemma term_id {α : Arrow a a} {f : DAcross α.res X X}
    (s : α.scal = .id _) (e : f.total = 𝟙 _) :
    α.term h h f = (a.term h X).id :=
  Panel.Map.ext s (fun j => trRG_id (trId _ s (NatTrans.congr_app e j)))

lemma term_comp (z : IsNilpotent (p : T))
    {α : Arrow a b} {β : Arrow b c} {γ : Arrow a c}
    {f : DAcross α.res Y X} {g : DAcross β.res Z Y} {r : DAcross γ.res Z X}
    (s : β.scal.comp α.scal = γ.scal) (e : g.total ≫ f.total = r.total) :
    (β.term i z g).comp (α.term h i f) = γ.term h z r :=
  Panel.Map.ext s (fun j => trRG_comp (trComp _ _ _ s (NatTrans.congr_app e j)))

lemma term_square {b' : Base p V l'} {Y' : Diagram J l'}
    (z : IsNilpotent (p : T)) (i' : IsNilpotent (p : V))
    {α : Arrow a b} {β : Arrow b c} {α' : Arrow a b'} {β' : Arrow b' c}
    {f : DAcross α.res Y X} {g : DAcross β.res Z Y}
    {f' : DAcross α'.res Y' X} {g' : DAcross β'.res Z Y'}
    (s : β.scal.comp α.scal = β'.scal.comp α'.scal)
    (e : g.total ≫ f.total = g'.total ≫ f'.total) :
    (β.term i z g).comp (α.term h i f) = (β'.term i' z g').comp (α'.term h i' f') :=
  Panel.Map.ext s (fun j => trRG_square (trSquare _ _ _ _ s (NatTrans.congr_app e j)))

end Arrow

def loom (a : Base p R k) (X : Diagram J k) : Loom J p R where
  term n := (a.level n).term (Tr.nil ..) X
  step n := (a.step n).term _ _ (.refl X)
  step_s _ := rfl

def Arrow.loom (α : Arrow a b) (f : DAcross α.res Y X) :
    (a.loom X).Map (b.loom Y) where
  scal := α.scal
  app n := (α.level n).term (Tr.nil ..) (Tr.nil ..) f
  app_s _ := rfl
  comm n := term_square _ _ _ _ (Tr.square _)
    (show 𝟙 _ ≫ f.total = f.total ≫ 𝟙 _ by simp)

end Base

section Transport
-- Transport along equality of the input sequences.
universe r s

lemma Cup.Seq.ext {A B : Cup.Seq.{r} R}
    (e : ∀ n, A.slot n = B.slot n)
    (t : ∀ n, A.step n ≍ B.step n) :
    A = B := by
  cases A; cases B; cases funext e
  cases funext (fun n => eq_of_heq (t n))
  rfl

lemma Inverse.total_hcongr {A A' : Cup.Seq.{r} R} {B B' : Cup.Seq.{s} S}
    (a : A = A') (b : B = B')
    (f : A.inv.Hom B.inv) (f' : A'.inv.Hom B'.inv)
    (e : ∀ n, f.app n ≍ f'.app n) :
    @HEq (A.limit.cx ⟶ₖ B.limit.cx) f.total (A'.limit.cx ⟶ₖ B'.limit.cx) f'.total := by
  subst A'; subst B'
  cases Inverse.Hom.ext (funext fun n => eq_of_heq (e n))
  rfl

lemma Panel.ext {P Q : Panel.{u,v,r} J R}
    (obj : ∀ j, P.obj j = Q.obj j)
    (res : ∀ {i j} (u : i ⟶ j), P.res u ≍ Q.res u) :
    P = Q := by
  cases P; cases Q; cases funext obj
  congr
  funext i j u
  exact eq_of_heq (res u)

def Panel.change {P Q : Panel.{u,v,r} J R} (e : P = Q) : P.Map Q where
  scal := .id _
  app := by subst Q; exact fun _ => .id _
  ok := by subst Q; exact P.id.ok
  nat := by subst Q; exact P.id.nat

lemma Panel.change_qiso {P Q : Panel.{u,v,r} J R} (e : P = Q) (j : J) :
    ((Panel.change e).app j).Qiso := by
  subst Q; exact Cx.Hom.qiso_id

lemma Panel.change_square {P P' : Panel.{u,v,r} J R} {Q Q' : Panel.{u,v,s} J S}
    (a : P = P') (b : Q = Q')
    {f : P.Map Q} {g : P'.Map Q'}
    (s : f.scal = g.scal) (e : ∀ j, f.app j ≍ g.app j) :
    (change b).comp f = g.comp (change a) := by
  subst P'; subst Q'
  cases Panel.Map.ext s (fun j => eq_of_heq (e j))
  rfl

lemma Cup.rg_pre {s : Site} {M : CDGASh s} (d : M.ConstMap S)
    (σ : R →+* S) :
    Cup.rg (d.pre σ) = (Cup.rg d).along σ := rfl

end Transport

namespace Base

variable (a : Base p R k) (X : Diagram J k)

lemma seq_eq (j) : (a.layer (X.obj j)).seq = (a.loom X).seq j := by
  apply Cup.Seq.ext
  · exact fun n => Cup.rg_pre ((a.level n).coeff _ (X.obj j)) _
  · exact fun _ => HEq.rfl

lemma trRG_heq {s : Site} {t : Site} {X : TraySh s} {Y : TraySh t}
    {f g : X.Arrow Y} (e : f = g) : trRG f ≍ trRG g :=
  heq_of_eq (congrArg trRG e)

attribute [local irreducible] Cup.Seq.limit CxSh.god
lemma panel_eq : a.panel X = (a.loom X).total := by
  refine Panel.ext (fun j => congrArg Cup.Seq.limit (a.seq_eq X j)) ?_
  intro i j u
  refine Inverse.total_hcongr (a.seq_eq X j) (a.seq_eq X i)
    (a.id.layer (.ofHom (X.map u))).inv ((a.loom X).resSeq u) ?_
  intro n
  exact trRG_heq (Arrow.trCongr (Tr.nil ..) (Tr.nil ..)
    (α := a.id.level n) (α' := (a.level n).id)
    (f := .ofHom (X.map u)) (g := .ofHom (X.map u)) Tr.map_id rfl)

def feed : (a.panel X).Map (a.loom X).total :=
  Panel.change (a.panel_eq X)

lemma Arrow.feed {a : Base p R k} {b : Base p S l} (α : Arrow a b)
    {X : Diagram J k} {Y : Diagram J l}
    (f : DAcross α.res Y X) :
    (b.feed Y).comp (α.panel f) = (α.loom f).total.comp (a.feed X) :=
  Panel.change_square _ _ rfl fun j =>
    Inverse.total_hcongr (a.seq_eq X j) (b.seq_eq Y j)
      (α.layer (f.app j)).inv ((α.loom f).seq j) (fun _ => HEq.rfl)

end Base

attribute [local irreducible] Cell.coh Cx.H Cell.cohNat

lemma Panel.Map.value_bij {P : Panel J R} {Q : Panel J S} (f : P.Map Q)
    (h : ∀ j, (f.app j).Qiso) : f.value.Bij := by
  intro s
  cases s with
  | atObj j i => exact h j i
  | atCell Y i => exact Y.qiso_cohNat (f := f.trans) (fun _ => h _) i

namespace Base

variable (a : Base p R k) (X : Diagram J k)

lemma feed_bij : (a.feed X).value.Bij :=
  Panel.Map.value_bij _ (Panel.change_qiso (a.panel_eq X))

lemma feed_bc : (a.feed X).value.BC :=
  (Packet.Map.bc_iff (show Function.Bijective (a.feed X).value.scal from
      Function.bijective_id)).mpr (a.feed_bij X)

def proj (n : ℕ) : (a.packet X).Map ((a.loom X).term n).packet :=
  ((a.loom X).proj n).value.comp (a.feed X).value

lemma Arrow.proj {a : Base p R k} {b : Base p S l} (α : Arrow a b)
    {X : Diagram J k} {Y : Diagram J l} (f : DAcross α.res Y X) (n) :
    (b.proj Y n).comp (α.map f) = ((α.loom f).app n).value.comp (a.proj X n) :=
  calc
    _ = _ := Packet.Map.comp_assoc ..
    _ = _ := congrArg _ (Panel.Map.square (α.feed f))
    _ = _ := (Packet.Map.comp_assoc ..).symm
    _ = _ := congrArg (fun z => Packet.Map.comp z _) (Panel.Map.square ((α.loom f).proj n))
    _ = _ := Packet.Map.comp_assoc ..

end Base

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
