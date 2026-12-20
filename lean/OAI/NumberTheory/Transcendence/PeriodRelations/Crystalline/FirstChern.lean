module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogComplex
public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.WittVectors

/-!
# dlog on towers and the crystalline first Chern class

`H.c1`, `V.c1`. We lift dlog from the residue of a PD tray via
a two term resolution and do this on towers, giving the class directly
in the derived limit. No Mittag-Leffler or properness conditions for
the class or its functoriality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open Cx

/-- Sequence of complexes of sheaves (on possibly varying sites). -/
structure Steps where
  site : ℕ → Site.{0}
  slot (n : ℕ) : CxSh.{0,0} (site n)
  step (n : ℕ) : (slot (n+1)).Arrow (slot n)

namespace Steps

variable (A B C D : Steps)

structure Map where
  app (n : ℕ) : (A.slot n).Arrow (B.slot n)
  comm (n : ℕ) : (B.step n).comp (app (n+1)) = (app n).comp (A.step n)

def inv : Inverse where
  slot n := (A.slot n).Rsections
  step n := (A.step n).rg

abbrev total := A.inv.total

variable {A B C D}

def Map.inv (f : Map A B) : A.inv.Hom B.inv where
  app n := (f.app n).rg
  comm n :=
    (CxSh.Arrow.rg_comp _ _).symm.trans
      ((congrArg CxSh.Arrow.rg (f.comm n)).trans (CxSh.Arrow.rg_comp _ _))

def Map.total (f : Map A B) : A.total ⟶ₖ B.total := f.inv.total

lemma Map.qiso (f : Map A B) (h : ∀ n, (f.app n).rg.Qiso) :
    f.total.Qiso := f.inv.qiso h

variable (A) in
structure Span {S : Site.{0}} (X : CxSh.{0,0} S) where
  app (n : ℕ) : X.Arrow (A.slot n)
  comm (n : ℕ) : (A.step n).comp (app (n+1)) = app n

variable {S T : Site} {X : CxSh S} {Y : CxSh T}

def Span.total (f : Span A X) : X.Rsections ⟶ₖ A.total :=
  holim.lift _ (fun n => (f.app n).rg) (fun n =>
    (CxSh.Arrow.rg_comp _ _).symm.trans (congrArg CxSh.Arrow.rg (f.comm n)))

lemma span_square (f : Span A X) (g : Map A B) (f' : X.Arrow Y) (g' : Span B Y)
    (h : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp f') :
    g.total.comp f.total = g'.total.comp f'.rg := by
  refine Hom.ext fun i x => Inverse.eq _ _ (fun n => ?_) (fun n => ?_)
  · exact Hom.congr_f ((CxSh.Arrow.rg_comp _ _).symm.trans
      ((congrArg CxSh.Arrow.rg (h n)).trans (CxSh.Arrow.rg_comp _ _))) x
  · exact map_zero ((g.app n).rg.f _)

lemma map_square (f : Map A B) (g : Map B D) (f' : Map A C) (g' : Map C D)
    (h : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp (f'.app n)) :
    g.total.comp f.total = g'.total.comp f'.total := by
  rw [Map.total, Map.total, Map.total, Map.total, ← Inverse.Hom.total_comp,
    ← Inverse.Hom.total_comp]
  exact congrArg _ (Inverse.Hom.ext (funext fun n =>
    (CxSh.Arrow.rg_comp _ _).symm.trans
      ((congrArg CxSh.Arrow.rg (h n)).trans (CxSh.Arrow.rg_comp _ _))))

end Steps

lemma H_square {X Y Z W : Cx} {f : X ⟶ₖ Y} {g : Y ⟶ₖ W} {d : X ⟶ₖ Z} {e : Z ⟶ₖ W}
    (h : g.comp f = e.comp d) {i : ℤ} (x : X.H i) :
    g.H _ (f.H _ x) = e.H _ (d.H _ x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, h, Hom.comp_H, AddMonoidHom.comp_apply]

/-- Tower of trays in positive torsion. -/
structure PDSeq where
  site : ℕ → Site.{0}
  tray (n : ℕ) : TraySh.{0,0} (site n)
  step (n : ℕ) : (tray (n+1)).Arrow (tray n)
  tor (n) : PDLog.Torsion (tray n)

namespace PDSeq

variable {S T : Site}

def units {P : PLRingSh S} {Q : PLRingSh T} (f : P.Arrow Q) :
    (unitsOne P.A).Arrow (unitsOne Q.A) :=
  unitsOneMap f.toMap.ring

lemma units_comp {U : Site} {P : PLRingSh S} {Q : PLRingSh T} {R : PLRingSh U}
    (g : Q.Arrow R) (f : P.Arrow Q) :
    units (g.comp f) = (units g).comp (units f) := by
  refine CxSh.Arrow.ext rfl (fun p => heq_of_eq (single.desc_ext (fun u => ?_)))
  erw [CxSh.Arrow.comp_app, Hom.comp_f, AddMonoidHom.comp_apply]
  unfold units
  erw [unitsOneMap_mk, unitsOneMap_mk, unitsOneMap_mk]

variable (A B : PDSeq)

structure Map where
  app (n : ℕ) : (A.tray n).Arrow (B.tray n)
  comm (n : ℕ) : (B.step n).comp (app (n+1)) = (app n).comp (A.step n)

def residue : Steps where
  site := A.site
  slot n := unitsOne (A.tray n).res.A
  step n := units (A.step n).res

def roof : Steps where
  site := A.site
  slot n := PDLog.roof (A.tray n)
  step n := PDLog.map (A.step n)

def form : Steps where
  site := A.site
  slot n := (A.tray n).cdga.cx
  step n := (A.step n).cdga.cx

def project : A.roof.Map A.residue where
  app n := (PDLog.project (A.tray n)).arrow
  comm n := (PDLog.project_map (A.step n)).symm

def log : A.roof.Map A.form where
  app n := (PDLog.log (A.tor n)).arrow
  comm n := PDLog.log_map (A.step n) _ _

lemma project_qiso : A.project.total.Qiso := by
  refine Steps.Map.qiso _ (fun n => ?_)
  have h : (PDLog.project (A.tray n)).Qiso :=
    Two.qiso _ (PDLog.surj _)
  have t := h.rg
  rw [← CxSh.Hom.rg_arrow] at t
  exact t

/-- dlog on cohomology, at the derived inverse limit level. -/
def op (i : ℤ) : A.residue.total.H i →+ A.form.total.H i :=
  (A.log.total.H i).comp (AddEquiv.ofBijective _ (A.project_qiso i)).symm

private lemma apply_inv {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : X →+ Z) (h : Function.Bijective f) (x : X) :
    g.comp (AddEquiv.ofBijective f h).symm (f x) = g x :=
  congrArg g ((AddEquiv.ofBijective f h).symm_apply_apply x)

lemma op_project {i : ℤ} (x) :
    A.op i (A.project.total.H i x) = A.log.total.H i x :=
  apply_inv (A.project.total.H i) (A.log.total.H i) _ x

variable {A B}

namespace Map

variable (f : Map A B)

lemma res_square (n : ℕ) :
    (B.step n).res.comp (f.app (n+1)).res =
      (f.app n).res.comp (A.step n).res := by
  rw [← TraySh.Arrow.comp_res, f.comm, TraySh.Arrow.comp_res]

def residue : A.residue.Map B.residue where
  app n := units (f.app n).res
  comm n :=
    (units_comp _ _).symm.trans
      ((congrArg units (f.res_square n)).trans (units_comp _ _))

def roof : A.roof.Map B.roof where
  app n := PDLog.map (f.app n)
  comm n :=
    (PDLog.map_comp _ _).symm.trans
      ((congrArg PDLog.map (f.comm n)).trans (PDLog.map_comp _ _))

lemma form_comp {U : Site} {X : TraySh S} {Y : TraySh T} {Z : TraySh U}
    (g : Y.Arrow Z) (h : X.Arrow Y) :
    (g.comp h).cdga.cx = g.cdga.cx.comp h.cdga.cx := by
  rw [TraySh.Arrow.comp_cdga, CDGASh.Arrow.comp_cx]

def form : A.form.Map B.form where
  app n := (f.app n).cdga.cx
  comm n := (form_comp _ _).symm.trans
    ((congrArg (fun u => u.cdga.cx) (f.comm n)).trans (form_comp _ _))

lemma op (i : ℤ) (x) :
    f.form.total.H i (A.op i x) =
      B.op i (f.residue.total.H i x) := by
  obtain ⟨y,rfl⟩ := (A.project_qiso i).surjective x
  rw [H_square (Steps.map_square A.project f.residue f.roof B.project
    (fun n => (PDLog.project_map (f.app n)).symm)), op_project, op_project]
  exact H_square (Steps.map_square A.log f.form f.roof B.log
    (fun n => PDLog.log_map (f.app n) _ _)) y

end Map

variable (A)

structure Anchor (P : PLRingSh S) where
  app (n : ℕ) : P.Arrow (A.tray n).res
  comm (n) : (A.step n).res.comp (app (n+1)) = app n

variable {A} {P : PLRingSh S} {Q : PLRingSh T}

def Anchor.span (g : A.Anchor P) : A.residue.Span (unitsOne P.A) where
  app n := units (g.app n)
  comm n := (units_comp _ _).symm.trans (congrArg units (g.comm n))

def Anchor.op (g : A.Anchor P) (i : ℤ) :
    (unitsOne P.A).Rsections.H i →+ A.form.total.H i :=
  (A.op i).comp (g.span.total.H i)

lemma Anchor.map (g : A.Anchor P) (j : B.Anchor Q)
    (f : Map A B) (u : P.Arrow Q)
    (h : ∀ n, (f.app n).res.comp (g.app n) = (j.app n).comp u)
    (i : ℤ) (x) :
    f.form.total.H i (g.op i x) =
      j.op i ((units u).rg.H i x) := by
  rw [op, op, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.op]
  exact congrArg _ (H_square (Steps.span_square g.span f.residue _ j.span fun n =>
    (units_comp _ _).symm.trans ((congrArg units (h n)).trans (units_comp _ _))) x)

end PDSeq

/-! ## First Chern class in crystalline cohomology -/

open CategoryTheory AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]
variable {k l R S : Type} [CommRing k] [CommRing l] [CommRing R] [CommRing S]

namespace Base

lemma torsion {T : Site} {A : TraySh T} (c : A.cdga.ConstMap R)
    (h : IsNilpotent (p : R)) : PDLog.Torsion A := by
  obtain ⟨n,h⟩ := h
  have hp : 0 < p^n := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨p^n, fun s => ?_⟩
  let f : R →+* (A.stalk s).deg0 := (A.stalk s).constants.subtype.comp (c.app s)
  rw [← map_natCast f, show ((p^n).factorial : R) = 0 from ?_, map_zero]
  have e : ((p^n : ℕ) : R) ∣ _ := Nat.cast_dvd_cast (Nat.dvd_factorial hp le_rfl)
  rwa [Nat.cast_pow, h, zero_dvd_iff] at e

variable (a : Base p R k)

def seq (X : Fam k) : PDSeq where
  site _ := _
  tray := a.trayAt X
  step := a.trayStep X
  tor n := torsion ((a.level n).coeff _ X) (Tr.nil ..)

def label (h : IsNilpotent (p : R)) (X : Fam k) :
    X.total.PL.Arrow (a.tray h X).res :=
  ((a.valid h X).residue ⊤).arrow

variable {a} {b : Base p S l} {X : Fam k} {Y : Fam l}

attribute [local irreducible] TraySh.U TraySh.U.map

lemma Arrow.tr_label (h : IsNilpotent (p : R)) (i : IsNilpotent (p : S))
    (α : Arrow a b) (f : Across α.res Y X) :
    (α.trMap h i f).arrow.res.comp (a.label h X) =
      (b.label i Y).comp f.hom.pl.arrow := by
  have t := (a.valid h X).map_residue (b.valid i Y) (le_refl ⊤)
    (pd_map _ h i) _ (α.chart f)
  have u := congrArg PLRingSh.Map.arrow t
  rw [PLRingSh.Map.pre_arrow, PLRingSh.Map.post_arrow] at u
  exact u

variable (a) in
def anchor (X : Fam k) : (a.seq X).Anchor X.total.PL where
  app n := (a.level n).label _ X
  comm n := by
    have t := (a.step n).tr_label (Tr.nil ..) (Tr.nil ..) (.refl X)
    have e : (Across.refl X).hom.pl.arrow = .id _ := by rw [Across.refl_hom]; exact LogSch.id_pl _
    rw [e, PLRingSh.Arrow.comp_id] at t
    exact t

def Arrow.seqMap (α : Arrow a b) (f : Across α.res Y X) :
    (a.seq X).Map (b.seq Y) where
  app := α.trayAt f
  comm := α.trayStep_comm f

lemma Arrow.anchor (α : Arrow a b) (f : Across α.res Y X) (n) :
    ((α.seqMap f).app n).res.comp ((a.anchor X).app n) =
      ((b.anchor Y).app n).comp f.hom.pl.arrow :=
  (α.level n).tr_label _ _ f

/-- First Chern class via log on units, with input as in de Rham.
Defined also with log structures, and with other coefficient bases. -/
def c1 (a : Base p R k) (X : Fam k) (L : X.total.X.Line) :
    (a.crystal X).cx.H 2 :=
  (a.anchor X).op 2 (unitClass L)

lemma c1_iso {L M : X.total.X.Line} (h : L.Isomorphic M) :
    a.c1 X L = a.c1 X M := by rw [c1, c1, unitClass_iso h]

lemma c1_mul (L M : X.total.X.Line) :
    a.c1 X (L*M) = a.c1 X L + a.c1 X M := by rw [c1, unitClass_mul, map_add]; rfl

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Inverse.total Inverse.Hom.total

lemma Arrow.seq_form (α : Arrow a b) (f : Across α.res Y X) :
    (α.seqMap f).form.total = α.pull f := rfl

lemma Arrow.c1 (α : Arrow a b) (f : Across α.res Y X) (L : X.total.X.Line) :
    (α.pull f).H 2 (a.c1 X L) = b.c1 Y (f.hom.hom.lineMap L) := by
  have t := (a.anchor X).map (b.anchor Y) (α.seqMap f) _ (α.anchor f) 2 (unitClass L)
  have s := congrArg ((b.anchor Y).op 2) (unitClass_map f.hom.hom.map𝒪 L)
  have u := t.trans s
  rw [Arrow.seq_form] at u
  exact u

end Base

namespace H

variable (p) [CharP k p] [CharP l p]

def c1 (X : SchFT k) (L : X.X.Line) : H p X 2 :=
  (witt p k).c1 (ordinary X) L

lemma c1_iso (X : SchFT k) {L M : X.X.Line} (h : L.Isomorphic M) :
    c1 p X L = c1 p X M :=
  Base.c1_iso (X := ordinary X) h

lemma c1_mul (X : SchFT k) (L M : X.X.Line) :
    c1 p X (L*M) = c1 p X L + c1 p X M :=
  Base.c1_mul (X := ordinary X) L M

variable {X : SchFT k} {Y : SchFT l}

lemma map_c1 (τ : k →+* l) (f : Y.X ⟶ X.X) (w) (L) :
    map p τ f w 2 (c1 p X L) = c1 p Y (f.lineMap L) :=
  (witt.map p τ).c1 (.ordinary _ _ w) L

lemma pull_c1 {Y : SchFT k} (f : Y ⟶ X) (L) :
    pull p f 2 (c1 p X L) = c1 p Y (f.hom.lineMap L) :=
  map_c1 p _ _ _ _

end H

namespace V

variable [CharP k p] [CharP l p]

def c1 (e : WittVector p k →+* R) (X : SchFT k) (L : X.X.Line) : V p X e 2 :=
  of e (H.c1 p X L)

variable {e : WittVector p k →+* R} {d : WittVector p l →+* S}
variable {X : SchFT k} {Y : SchFT l}

lemma map_c1 (τ : k →+* l) (f : Y.X ⟶ X.X) (w) (σ : R →+* S) (s) (L) :
    map τ f w σ s 2 (c1 e X L) = c1 d Y (f.lineMap L) := by
  rw [c1, map_of, H.map_c1]
  rfl

lemma pull_c1 {Y : SchFT k} (f : Y ⟶ X) (L) :
    pull e f 2 (c1 e X L) = c1 e Y (f.hom.lineMap L) := by
  rw [c1, pull_of, H.pull_c1]
  rfl

end V
end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
