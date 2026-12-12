module

public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Residue
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx

/-!
# Generizations on tray sheaves
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Site.Gen
variable {S : Site} {T : Site} {x y : S.pt} (g : S.Gen x y)

section
variable {A : S.pt → Type*}

abbrev actMon [∀ p, Monoid (A p)] (a : Sheets A) [ha : a.HasMul] :
    A x →* A y where
  toFun := g.act a
  map_one' := g.act_global ha.one
  map_mul' := g.act_map₂ ha.mul

lemma act_sub_val {a : Sheets A} {P : ∀ p, A p → Prop}
    (h : a.Open P) (v : {x' // P x x'}) :
    (g.act h.sub v).val = g.act a v.val := (g.act_map h.map_val v).symm

lemma act_mem_open {a : Sheets A} {P : ∀ p, A p → Prop}
    (h : a.Open P) {v : A x} (hv : P x v) : P y (g.act a v) :=
  g.act_sub_val h ⟨v,hv⟩ ▸ (g.act h.sub ⟨v,hv⟩).property

lemma act_arrow {B : T.pt → Type*} {b : Sheets B} {a : Sheets A} {f : Geom S T}
    {u : ∀ p, B (f p) → A p} (h : (f.pullSheets b).Map a u) (v : B (f x)) :
    g.act a (u x v) = u y ((g.push f).act b v) := by
  rw [push_act]
  exact g.act_map h v

end

abbrev actPL (A : PLRingSh S) : (A.stalk x).Hom (A.stalk y) where
  ring := g.actRing A.A
  log := ⟨g.actMon A.log.sheets, fun v => (g.act_map A.log.good v).symm⟩

lemma actPL_const (A : PLRing) : g.actPL (.const S A) = .id A :=
  PLRing.Hom.ext (RingHom.ext g.act_const) (MonoidHom.ext g.act_const)

lemma actPL_arrow {B : PLRingSh T} {A : PLRingSh S} {f : Geom S T}
    (u : B.Map A f) :
    (g.actPL A).comp (u.stalk x) = (u.stalk y).comp ((g.push f).actPL B) :=
  PLRing.Hom.ext (RingHom.ext (g.act_arrow u.ring.good))
    (MonoidHom.ext (g.act_arrow u.log.good))

lemma actPL_nat {B : PLRingSh S} {A : PLRingSh S} (u : B.Hom A) :
    (g.actPL A).comp (u.stalk x) = (u.stalk y).comp (g.actPL B) := by
  rw [g.actPL_arrow u, push_id]
  rfl

abbrev actCDGA (A : CDGASh S) : (A.stalk x).Hom (A.stalk y) where
  f := { g.actAdd A.sheets, g.actMon A.sheets with }
  map_mem := g.act_mem_open (A.open_deg _)
  map_sign := g.act_map A.map_sign
  map_d := g.act_map A.map_d

lemma actCDGA_f0 (A : CDGASh S) : (g.actCDGA A).f0 = g.actRing A.deg0 :=
  RingHom.ext fun v => GA.Piece.ext (g.act_map (A.map_piece_val 0) v)

lemma actCDGA_cx (A : CDGASh S) : (g.actCDGA A).cx = g.actCx A.cx :=
  Cx.Hom.ext fun i v => GA.Piece.ext (g.act_map (A.map_piece_val i) v)

lemma actCDGA_const (A : CDGA) : g.actCDGA (.const S A) = .id A :=
  CDGA.Hom.ext g.act_const

lemma actCDGA_arrow {B : CDGASh T} {A : CDGASh S} {f : Geom S T}
    (u : CDGASh.Map f B A) :
    (g.actCDGA A).comp (u.app x) = (u.app y).comp ((g.push f).actCDGA B) :=
  CDGA.Hom.ext (g.act_arrow u.map)

lemma actCDGA_nat {B : CDGASh S} {A : CDGASh S} (u : B.Hom A) :
    (g.actCDGA A).comp (u.app x) = (u.app y).comp (g.actCDGA B) := by
  rw [g.actCDGA_arrow u, push_id]
  rfl

abbrev actTray (A : TraySh S) : (A.stalk x).Hom (A.stalk y) where
  toCDGA := g.actCDGA A.cdga
  map_F := g.act_mem_open (A.open_F _)
  map_dpow n v hv := by
    rw [actCDGA_f0]
    have h := g.act_map (A.map_pd n) ⟨v,hv⟩
    rw [act_sub_val] at h
    exact h
  log := ⟨g.actMon A.mon, fun v => GA.Piece.ext (g.act_map A.map_α v).symm⟩
  map_dlog := g.act_map A.map_dlog

lemma actTray_src (A : TraySh S) : (g.actTray A).src = g.actPL A.src :=
  PLRing.Hom.ext (g.actCDGA_f0 A.cdga) rfl

lemma actTray_res (A : TraySh S) : (g.actTray A).res = g.actPL A.res := by
  apply (A.stalk x).res_ext
  rw [Tray.Hom.res_red, actTray_src]
  exact (g.actPL_nat A.red).symm

lemma actTray_CDGA (A : TraySh S) : (g.actTray A).toCDGA = g.actCDGA A.cdga := rfl

lemma actTray_cx (A : TraySh S) : (g.actTray A).toCDGA.cx = g.actCx A.cdga.cx :=
  g.actCDGA_cx A.cdga

lemma actTray_const (A : Tray) : g.actTray (.const S A) = .id A :=
  Tray.Hom.ext g.act_const g.act_const

lemma actTray_arrow {B : TraySh T} {A : TraySh S} {f : Geom S T}
    (u : TraySh.Map f B A) :
    (g.actTray A).comp (u.app x) = (u.app y).comp ((g.push f).actTray B) :=
  Tray.Hom.ext (g.act_arrow u.map) (g.act_arrow u.map_mon)

lemma actTray_nat {B : TraySh S} {A : TraySh S} (u : B.Hom A) :
    (g.actTray A).comp (u.app x) = (u.app y).comp (g.actTray B) := by
  rw [g.actTray_arrow u, push_id]
  rfl

end OAI.NumberTheory.Transcendence.Site.Gen
