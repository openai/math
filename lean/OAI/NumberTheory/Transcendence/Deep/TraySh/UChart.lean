module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.U
public import OAI.NumberTheory.Transcendence.Deep.TraySh.BaseChart
public import OAI.NumberTheory.Transcendence.Deep.TraySh.UValid

/-!
# Universal tray from a chart

For chart c over B, valid for the PD base d (`hc : c.Valid d`):

* `hc.univ L` universal tray using d.tray as constant base.
* `hc.base L` is a tray chart, so has e.g. `scal`.
* `hc.map hc' hle m p h` to another chart. Here `hle : L' ≤ L`,
  `m : d.Map d' φ`, p a map (potentially across sites) of pre-log rings
  and `h : c.post p = c'.pre φ`. Use `map_base`/ `map_scal`,
  `comp_map`, `map_arrow_congr`.
* `hc.eval L b r h` into D.plus. Here b a tray chart over d.tray,
  r a map of pre-log rings into D.res, `h : c.post r = b.source.post D.red`.
* `hc.direct b r h` needs additionally `ha : D.At L`, `k : D.Dry`.
* `eval_naturality`, `direct_naturality` for compatibility.

For sheaves and diagrams, always pointwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

open CategoryTheory

universe u v w
variable {J I : Type*} [Category* J] [Category* I]
variable {B : PLRing.{u, u}} {B' : PLRing.{v, v}} {C : PLRing.{w, w}}
variable {d : PDBase B} {d' : PDBase B'} {e : PDBase C}

namespace PLRingSh.Chart.Valid

variable {S T V W : Site}
variable {P : PLRingSh S} {P' : PLRingSh T} {Q : PLRingSh V}
variable {c : Chart B P} {c' : Chart B' P'} {t : Chart C Q}
variable {g : Geom T S} {k : Geom V T}

@[implicit_reducible]
def boundary (hc : c.Valid d) : (TraySh.const S d.tray).res.Hom P :=
  let a := (c.desc d hc).toMap.pre (TraySh.constRes _ _)
  -- definally a; specify stalks to make the defeq more transparent
  { ring := ⟨fun z => (hc z).boundary.ring, a.ring.good⟩
    log := ⟨fun z => (hc z).boundary.log, a.log.good⟩ }

/-- Universal tray over a PD base. -/
abbrev univ (hc : c.Valid d) (L : ℕ∞) : TraySh S :=
  (TraySh.const S d.tray).U L hc.boundary

def base (hc : c.Valid d) (L : ℕ∞) : TraySh.Chart d.tray (hc.univ L) :=
  (TraySh.Chart.const S _).post (TraySh.U.base L hc.boundary)

abbrev residue (hc : c.Valid d) (L : ℕ∞) : P.Hom (hc.univ L).res :=
  TraySh.U.residue L _

variable (hc : c.Valid d) (hc' : c'.Valid d') {L L' L'' : ℕ∞}

section
variable (L)

lemma boundary_stalk (z) : hc.boundary.stalk z = (hc z).boundary := rfl

lemma univ_stalk (z) : (hc.univ L).stalk z = (hc z).univ L := rfl

lemma base_stalk (z) : (hc.base L).stalk z = (hc z).base L := rfl

lemma base_toMap : (hc.base L).toMap = TraySh.U.base L hc.boundary := rfl

lemma residue_stalk (z) : (hc.residue L).stalk z = (hc z).residue L := rfl

lemma level : (hc.univ L).At L := TraySh.U.level L _

lemma triangle : c.post (hc.residue L) = (hc.base L).source.post (hc.univ L).red := by
  let a := (Chart.const S d.tray.res).post (TraySh.constResInv _ _)
  have h : (c.desc d hc).post (hc.residue L) = (hc.base L).res :=
    congrArg a.post (TraySh.U.comm L hc.boundary)
  rw [← (hc.base L).res_drop, ← h, post_pre, desc_drop]

end

variable {φ : B.Hom B'}

lemma square (m : d.Map d' φ) {p : P.Map P' g} (h : c.post p = c'.pre φ) :
    p.pre hc.boundary =
      (TraySh.constMap g (d.trayMap d' φ m)).res.post hc'.boundary :=
  PLRingSh.Map.ext_stalk <| fun z =>
    (hc (g z)).square (hc' z) m (p := p.stalk z) (Chart.congr_stalk h z)

abbrev map (hle : L' ≤ L) (m : d.Map d' φ) (p : P.Map P' g) (h : c.post p = c'.pre φ) :
    TraySh.Map g (hc.univ L) (hc'.univ L') :=
  TraySh.U.map hle _ p (hc.square hc' m h)

section
variable (hle : L' ≤ L) (m : d.Map d' φ) (p : P.Map P' g) (h : c.post p = c'.pre φ)

lemma map_app (z) :
    (hc.map hc' hle m p h).app z =
      (hc (g z)).map (hc' z) hle m (p.stalk z) (Chart.congr_stalk h z) := rfl

lemma map_base :
    (hc.base L).post (hc.map hc' hle m p h) =
      (hc'.base L').pre (d.trayMap d' φ m) :=
  congrArg (TraySh.Chart.const S d.tray).post
    (TraySh.U.map_base hle _ _ (hc.square hc' m h))

lemma map_residue :
    (hc.map hc' hle m p h).res.pre (hc.residue L) =
      p.post (hc'.residue L') :=
  TraySh.U.map_residue ..

lemma map_scal :
    (hc.base L).scal.Maps (hc'.base L').scal φ.ring
      (hc.map hc' hle m p h).cdga.arrow :=
  TraySh.Chart.scal_nat _ m (hc.map_base ..)

end

lemma map_id (L) :
    hc.map hc (le_refl L) d.map_id (.id P) rfl = .id _ :=
  TraySh.U.map_id L hc.boundary

lemma map_comp_chart {ψ : B'.Hom C}
    {q : P'.Map Q k} (h' : c'.post q = t.pre ψ)
    {p : P.Map P' g} (h : c.post p = c'.pre φ) :
    c.post (q.comp p) = t.pre (ψ.comp φ) := by
  rw [← Chart.post_post, h, ← Chart.post_pre, h', Chart.pre_pre]

lemma comp_map (ht : t.Valid e)
    (hle' : L'' ≤ L') {ψ : B'.Hom C} (m' : d'.Map e ψ)
    (q : P'.Map Q k) (h' : c'.post q = t.pre ψ)
    (hle : L' ≤ L) (m : d.Map d' φ)
    (p : P.Map P' g) (h : c.post p = c'.pre φ) :
    (hc'.map ht hle' m' q h').comp (hc.map hc' hle m p h) =
      hc.map ht (hle'.trans hle) (m'.mapComp m) (q.comp p) (map_comp_chart h' h) :=
  TraySh.U.comp_map ..

variable {hc hc'} in
lemma map_arrow_congr {hle : L' ≤ L} {ψ : B.Hom B'}
    {g' : Geom T S}
    {m : d.Map d' φ} {p : P.Map P' g} {h : c.post p = c'.pre φ}
    {m' : d.Map d' ψ} {q : P.Map P' g'} {h' : c.post q = c'.pre ψ}
    (e : φ = ψ) (ep : p.arrow = q.arrow) :
    (hc.map hc' hle m p h).arrow = (hc.map hc' hle m' q h').arrow := by
  have : g = g' := congrArg Arrow.base ep
  subst g' ψ
  have : p = q := Map.arrow_injective ep
  subst q
  rfl

/-! ## Evaluation -/

variable {D : TraySh V} {E : TraySh W} {i : Geom V S}
variable {j : Geom W T} {k : Geom W V}

@[implicit_reducible]
def evalData (b : TraySh.Chart d.tray D) (r : P.Map D.res i)
    (h : c.post r = b.source.post D.red) : TraySh.UBase i hc.boundary D where
  base := b.toMapOver i
  residue := r
  comm := PLRingSh.Map.ext_stalk <| fun z =>
    ((hc (i z)).evalData (b.stalk z) (r.stalk z) (Chart.congr_stalk h z)).comm

abbrev eval (L : ℕ∞) (b : TraySh.Chart d.tray D) (r : P.Map D.res i)
    (h : c.post r = b.source.post D.red) :
    TraySh.Map i (hc.univ L) (D.plus L) :=
  TraySh.U.eval L (hc.evalData b r h)

abbrev direct (b : TraySh.Chart d.tray D) (r : P.Map D.res i)
    (h : c.post r = b.source.post D.red) (ha : D.At L) (hJ : D.Dry) :
    TraySh.Map i (hc.univ L) D :=
  TraySh.U.directEval (hc.evalData b r h) ha hJ

section
variable (b : TraySh.Chart d.tray D) (r : P.Map D.res i)
variable (h : c.post r = b.source.post D.red) (ha : D.At L) (hJ : D.Dry)

lemma evalData_app (z) :
    (hc.evalData b r h).app z =
      (hc (i z)).evalData (b.stalk z) (r.stalk z) (Chart.congr_stalk h z) := rfl

lemma eval_app (z) :
    (hc.eval L b r h).app z =
      (hc (i z)).eval L (b.stalk z) (r.stalk z) (Chart.congr_stalk h z) := rfl

lemma direct_app (z) :
    (hc.direct b r h ha hJ).app z =
      (hc (i z)).direct (b.stalk z) (r.stalk z) (Chart.congr_stalk h z) (ha z) (hJ z) := rfl

lemma eval_base :
    (hc.base L).post (hc.eval L b r h) = b.post (D.plusBase L) :=
  congrArg (TraySh.Chart.const S d.tray).post
    (TraySh.U.eval_base L (hc.evalData b r h))

lemma direct_base :
    (hc.base L).post (hc.direct b r h ha hJ) = b :=
  congrArg (TraySh.Chart.const S d.tray).post
    (TraySh.U.directEval_base (hc.evalData b r h) ha hJ)

lemma eval_scal :
    (hc.base L).scal.Maps (b.post (D.plusBase L)).scal (.id _)
      (hc.eval L b r h).cdga.arrow :=
  TraySh.Chart.scal_post _ (hc.eval_base ..)

lemma direct_scal :
    (hc.base L).scal.Maps b.scal (.id _)
      (hc.direct b r h ha hJ).cdga.arrow :=
  TraySh.Chart.scal_post _ (hc.direct_base ..)

lemma eval_residue :
    (hc.eval L b r h).res.pre (hc.residue L) = r.post (D.plusBase L).res :=
  TraySh.U.eval_residue L (hc.evalData b r h)

lemma direct_residue :
    (hc.direct b r h ha hJ).res.pre (hc.residue L) = r :=
  TraySh.U.directEval_residue (hc.evalData b r h) ha hJ

end

section
variable (hle : L' ≤ L) (m : d.Map d' φ)
variable (p : P.Map P' g) (hp : c.post p = c'.pre φ)
variable (u : TraySh.Map k D E)
variable (b : TraySh.Chart d.tray D) (r : P.Map D.res i)
variable (h : c.post r = b.source.post D.red)
variable (b' : TraySh.Chart d'.tray E) (r' : P'.Map E.res j)
variable (h' : c'.post r' = b'.source.post E.red)

lemma eval_naturality
    (hb : b.post u = b'.pre (d.trayMap d' φ m))
    (hr : u.res.arrow.comp r.arrow = r'.arrow.comp p.arrow) :
    (u.plus hle).arrow.comp (hc.eval L b r h).arrow =
      (hc'.eval L' b' r' h').arrow.comp (hc.map hc' hle m p hp).arrow :=
  have e : i.comp k = g.comp j := congrArg Arrow.base hr
  TraySh.U.eval_naturality hle _ p (hc.square hc' m hp)
    u (hc.evalData b r h) (hc'.evalData b' r' h')
    (congrArg₂ (fun c : TraySh.Chart _ _ => fun i => (c.toMapOver i).arrow) hb e) hr

lemma direct_naturality (ha : D.At L) (hJ : D.Dry) (ha' : E.At L') (hJ' : E.Dry)
    (hb : b.post u = b'.pre (d.trayMap d' φ m))
    (hr : u.res.arrow.comp r.arrow = r'.arrow.comp p.arrow) :
    u.arrow.comp (hc.direct b r h ha hJ).arrow =
      (hc'.direct b' r' h' ha' hJ').arrow.comp (hc.map hc' hle m p hp).arrow :=
  have e : i.comp k = g.comp j := congrArg Arrow.base hr
  TraySh.U.directEval_naturality hle _ p (hc.square hc' m hp)
    u (hc.evalData b r h) (hc'.evalData b' r' h') ha hJ ha' hJ'
    (congrArg₂ (fun c : TraySh.Chart _ _ => fun i => (c.toMapOver i).arrow) hb e) hr

end

end PLRingSh.Chart.Valid


namespace PLRingCoeffs.Chart.Valid

variable {S T V W : Sites J}
variable {P : PLRingCoeffs S} {P' : PLRingCoeffs T} {Q : PLRingCoeffs V}
variable {c : Chart B P} {c' : Chart B' P'} {t : Chart C Q}
variable {g : T.Map S} {k : V.Map T}

@[implicit_reducible]
def boundary (hc : c.Valid d) : (TrayCoeffs.const S d.tray).res.Hom P where
  app z := (hc z).boundary
  naturality := ((c.desc d hc).toMap.pre (TrayCoeffs.constRes _ _)).naturality

/-- Universal tray over a PD base. -/
abbrev univ (hc : c.Valid d) (L : ℕ∞) : TrayCoeffs S :=
  (TrayCoeffs.const S d.tray).U L hc.boundary

def base (hc : c.Valid d) (L : ℕ∞) : TrayCoeffs.Chart d.tray (hc.univ L) :=
  (TrayCoeffs.Chart.const S _).post (TrayCoeffs.U.base L hc.boundary)

abbrev residue (hc : c.Valid d) (L : ℕ∞) : P.Hom (hc.univ L).res :=
  TrayCoeffs.U.residue L _

variable (hc : c.Valid d) (hc' : c'.Valid d') {L L' L'' : ℕ∞}

section
variable (L)

lemma boundary_app (z) : hc.boundary.app z = (hc z).boundary := rfl

lemma univ_obj (z) : (hc.univ L).obj z = (hc z).univ L := rfl

lemma base_app (z) : (hc.base L).app z = (hc z).base L := rfl

lemma base_toMap : (hc.base L).toMap = TrayCoeffs.U.base L hc.boundary := rfl

lemma residue_app (z) : (hc.residue L).app z = (hc z).residue L := rfl

lemma level : (hc.univ L).At L := TrayCoeffs.U.level L _

lemma triangle : c.post (hc.residue L) = (hc.base L).source.post (hc.univ L).red := by
  let a := (Chart.const S d.tray.res).post (TrayCoeffs.constResInv _ _)
  have h : (c.desc d hc).post (hc.residue L) = (hc.base L).res :=
    congrArg a.post (TrayCoeffs.U.comm L hc.boundary)
  rw [← (hc.base L).res_drop, ← h, post_pre, desc_drop]

end

variable {φ : B.Hom B'}

lemma square (m : d.Map d' φ) {p : PLRingCoeffs.Map g P P'} (h : c.post p = c'.pre φ) :
    p.pre hc.boundary =
      (TrayCoeffs.constMap g (d.trayMap d' φ m)).res.post hc'.boundary :=
  PLRingCoeffs.Map.ext <| funext fun z =>
    (hc z).square (hc' z) m (p := p.app z) (Chart.congr_app h z)

abbrev map (hle : L' ≤ L) (m : d.Map d' φ) (p : PLRingCoeffs.Map g P P') (h : c.post p = c'.pre φ) :
    TrayCoeffs.Map g (hc.univ L) (hc'.univ L') :=
  TrayCoeffs.U.map hle _ p (hc.square hc' m h)

section
variable (hle : L' ≤ L) (m : d.Map d' φ) (p : PLRingCoeffs.Map g P P') (h : c.post p = c'.pre φ)

lemma map_app (z) :
    (hc.map hc' hle m p h).app z =
      (hc z).map (hc' z) hle m (p.app z) (Chart.congr_app h z) := rfl

lemma map_base :
    (hc.base L).post (hc.map hc' hle m p h) =
      (hc'.base L').pre (d.trayMap d' φ m) :=
  congrArg (TrayCoeffs.Chart.const S d.tray).post
    (TrayCoeffs.U.map_base hle _ _ (hc.square hc' m h))

lemma map_residue :
    (hc.map hc' hle m p h).res.pre (hc.residue L) =
      p.post (hc'.residue L') :=
  TrayCoeffs.U.map_residue ..

lemma map_scal :
    (hc.base L).scal.Maps (hc'.base L').scal φ.ring
      (hc.map hc' hle m p h).cdga.arrow :=
  TrayCoeffs.Chart.scal_nat _ m (hc.map_base ..)

end

lemma map_id (L) :
    hc.map hc (le_refl L) d.map_id (.id P) rfl = .id _ :=
  TrayCoeffs.U.map_id L hc.boundary

lemma map_comp_chart {ψ : B'.Hom C}
    {q : PLRingCoeffs.Map k P' Q} (h' : c'.post q = t.pre ψ)
    {p : PLRingCoeffs.Map g P P'} (h : c.post p = c'.pre φ) :
    c.post (q.comp p) = t.pre (ψ.comp φ) := by
  rw [← Chart.post_post, h, ← Chart.post_pre, h', Chart.pre_pre]

lemma comp_map (ht : t.Valid e)
    (hle' : L'' ≤ L') {ψ : B'.Hom C} (m' : d'.Map e ψ)
    (q : PLRingCoeffs.Map k P' Q) (h' : c'.post q = t.pre ψ)
    (hle : L' ≤ L) (m : d.Map d' φ)
    (p : PLRingCoeffs.Map g P P') (h : c.post p = c'.pre φ) :
    (hc'.map ht hle' m' q h').comp (hc.map hc' hle m p h) =
      hc.map ht (hle'.trans hle) (m'.mapComp m) (q.comp p) (map_comp_chart h' h) :=
  TrayCoeffs.U.comp_map ..

variable {hc hc'} in
lemma map_arrow_congr {hle : L' ≤ L} {ψ : B.Hom B'}
    {g' : T.Map S}
    {m : d.Map d' φ} {p : PLRingCoeffs.Map g P P'} {h : c.post p = c'.pre φ}
    {m' : d.Map d' ψ} {q : PLRingCoeffs.Map g' P P'} {h' : c.post q = c'.pre ψ}
    (e : φ = ψ) (ep : p.arrow = q.arrow) :
    (hc.map hc' hle m p h).arrow = (hc.map hc' hle m' q h').arrow := by
  have : g = g' := congrArg Arrow.base ep
  subst g' ψ
  have : p = q := Map.arrow_injective ep
  subst q
  rfl

/-! ## Evaluation -/

variable {D : TrayCoeffs V} {E : TrayCoeffs W} {i : V.Map S}
variable {j : W.Map T} {k : W.Map V}

@[implicit_reducible]
def evalData (b : TrayCoeffs.Chart d.tray D) (r : PLRingCoeffs.Map i P D.res)
    (h : c.post r = b.source.post D.red) : TrayCoeffs.UBase i hc.boundary D where
  base := b.toMapOver i
  residue := r
  comm := PLRingCoeffs.Map.ext <| funext fun z =>
    ((hc z).evalData (b.app z) (r.app z) (Chart.congr_app h z)).comm

abbrev eval (L : ℕ∞) (b : TrayCoeffs.Chart d.tray D) (r : PLRingCoeffs.Map i P D.res)
    (h : c.post r = b.source.post D.red) :
    TrayCoeffs.Map i (hc.univ L) (D.plus L) :=
  TrayCoeffs.U.eval L (hc.evalData b r h)

abbrev direct (b : TrayCoeffs.Chart d.tray D) (r : PLRingCoeffs.Map i P D.res)
    (h : c.post r = b.source.post D.red) (ha : D.At L) (hJ : D.Dry) :
    TrayCoeffs.Map i (hc.univ L) D :=
  TrayCoeffs.U.directEval (hc.evalData b r h) ha hJ

section
variable (b : TrayCoeffs.Chart d.tray D) (r : PLRingCoeffs.Map i P D.res)
variable (h : c.post r = b.source.post D.red) (ha : D.At L) (hJ : D.Dry)

lemma evalData_app (z) :
    (hc.evalData b r h).app z =
      (hc z).evalData (b.app z) (r.app z) (Chart.congr_app h z) := rfl

lemma eval_app (z) :
    (hc.eval L b r h).app z =
      (hc z).eval L (b.app z) (r.app z) (Chart.congr_app h z) := rfl

lemma direct_app (z) :
    (hc.direct b r h ha hJ).app z =
      (hc z).direct (b.app z) (r.app z) (Chart.congr_app h z) (ha z) (hJ z) := rfl

lemma eval_base :
    (hc.base L).post (hc.eval L b r h) = b.post (D.plusBase L) :=
  congrArg (TrayCoeffs.Chart.const S d.tray).post
    (TrayCoeffs.U.eval_base L (hc.evalData b r h))

lemma direct_base :
    (hc.base L).post (hc.direct b r h ha hJ) = b :=
  congrArg (TrayCoeffs.Chart.const S d.tray).post
    (TrayCoeffs.U.directEval_base (hc.evalData b r h) ha hJ)

lemma eval_scal :
    (hc.base L).scal.Maps (b.post (D.plusBase L)).scal (.id _)
      (hc.eval L b r h).cdga.arrow :=
  TrayCoeffs.Chart.scal_post _ (hc.eval_base ..)

lemma direct_scal :
    (hc.base L).scal.Maps b.scal (.id _)
      (hc.direct b r h ha hJ).cdga.arrow :=
  TrayCoeffs.Chart.scal_post _ (hc.direct_base ..)

lemma eval_residue :
    (hc.eval L b r h).res.pre (hc.residue L) = r.post (D.plusBase L).res :=
  TrayCoeffs.U.eval_residue L (hc.evalData b r h)

lemma direct_residue :
    (hc.direct b r h ha hJ).res.pre (hc.residue L) = r :=
  TrayCoeffs.U.directEval_residue (hc.evalData b r h) ha hJ

end

section
variable (hle : L' ≤ L) (m : d.Map d' φ)
variable (p : PLRingCoeffs.Map g P P') (hp : c.post p = c'.pre φ)
variable (u : TrayCoeffs.Map k D E)
variable (b : TrayCoeffs.Chart d.tray D) (r : PLRingCoeffs.Map i P D.res)
variable (h : c.post r = b.source.post D.red)
variable (b' : TrayCoeffs.Chart d'.tray E) (r' : PLRingCoeffs.Map j P' E.res)
variable (h' : c'.post r' = b'.source.post E.red)

lemma eval_naturality
    (hb : b.post u = b'.pre (d.trayMap d' φ m))
    (hr : u.res.arrow.comp r.arrow = r'.arrow.comp p.arrow) :
    (u.plus hle).arrow.comp (hc.eval L b r h).arrow =
      (hc'.eval L' b' r' h').arrow.comp (hc.map hc' hle m p hp).arrow :=
  have e : i.comp k = g.comp j := congrArg Arrow.base hr
  TrayCoeffs.U.eval_naturality hle _ p (hc.square hc' m hp)
    u (hc.evalData b r h) (hc'.evalData b' r' h')
    (congrArg₂ (fun c : TrayCoeffs.Chart _ _ => fun i => (c.toMapOver i).arrow) hb e) hr

lemma direct_naturality (ha : D.At L) (hJ : D.Dry) (ha' : E.At L') (hJ' : E.Dry)
    (hb : b.post u = b'.pre (d.trayMap d' φ m))
    (hr : u.res.arrow.comp r.arrow = r'.arrow.comp p.arrow) :
    u.arrow.comp (hc.direct b r h ha hJ).arrow =
      (hc'.direct b' r' h' ha' hJ').arrow.comp (hc.map hc' hle m p hp).arrow :=
  have e : i.comp k = g.comp j := congrArg Arrow.base hr
  TrayCoeffs.U.directEval_naturality hle _ p (hc.square hc' m hp)
    u (hc.evalData b r h) (hc'.evalData b' r' h') ha hJ ha' hJ'
    (congrArg₂ (fun c : TrayCoeffs.Chart _ _ => fun i => (c.toMapOver i).arrow) hb e) hr

end

/-! ## Diagrams -/

lemma univ_move {i j} (a : i ⟶ j) :
    (hc.univ L).move a =
      (hc j).map (hc i) le_rfl d.map_id (P.move a) (c.naturality a) := rfl

variable (F : I ⥤ J)

lemma reindex_boundary :
    hc.boundary.reindex F = (hc.reindex F).boundary := rfl

lemma reindex_univ :
    (hc.univ L).reindex F = (hc.reindex F).univ L := rfl

lemma reindex_base :
    (hc.base L).reindex F = (hc.reindex F).base L := rfl

lemma reindex_map (hle : L' ≤ L) (m : d.Map d' φ)
    (p : Map g P P') (h : c.post p = c'.pre φ) :
    (hc.map hc' hle m p h).reindex F =
      (hc.reindex F).map (hc'.reindex F) hle m (p.reindex F)
        (congrArg (fun x => x.reindex F) h) := rfl

lemma univ_preMap {F G : I ⥤ J} (η : F ⟶ G) :
    (hc.univ L).preMap η =
      (hc.reindex G).map (hc.reindex F) le_rfl d.map_id (P.preMap η) (c.reindex_preMap η) :=
  rfl

variable (b : TrayCoeffs.Chart d.tray D) (r : Map i P D.res)
variable (h : c.post r = b.source.post D.red)

lemma reindex_eval :
    (hc.eval L b r h).reindex F =
      (hc.reindex F).eval L (b.reindex F) (r.reindex F)
        (congrArg (fun x => x.reindex F) h) := rfl

lemma reindex_direct (ha : D.At L) (hJ : D.Dry) :
    (hc.direct b r h ha hJ).reindex F =
      (hc.reindex F).direct (b.reindex F) (r.reindex F)
        (congrArg (fun x => x.reindex F) h)
        (ha.reindex F) (hJ.reindex F) := rfl

end PLRingCoeffs.Chart.Valid
end OAI.NumberTheory.Transcendence
