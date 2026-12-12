module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Universal
public import OAI.NumberTheory.Transcendence.Deep.Tray.U

/-!
# Functoriality and evaluation of the universal tray; diagrams

As in Deep.Tray.U. We give both individual-sheaf and diagram versions,
in `TraySh` and `TrayCoeffs` respectively:

* `B.U L f`, length L
* `U.map`, functoriality for squares of inputs with decreasing length.
  `U.shorter` for length decrease alone.
* `D.plus L`, `D.plusBase L`, `Map.plus`.
* `U.eval`, `U.directEval` (latter for targets `D.Dry`, meaning zero PD ideal).
  Natural across sites.
* `UData`, `U.lift` for complete evaluation data as in TraySh.Universal.

Everything pointwise. Reindex of diagrams strictly compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

namespace TraySh

def Map.copyApp {S T : Site} {A : TraySh S} {B : TraySh T} {g : Geom T S} (u : Map g A B)
    (v : ∀ p, (A.stalk (g p)).Hom (B.stalk p))
    (h : ∀ p, v p = u.app p) : Map g A B where
  app := v
  map := by rw [funext h]; exact u.map
  map_mon := by rw [funext h]; exact u.map_mon

variable {S T V W : Site} {B : TraySh S} {B' : TraySh T} {B'' : TraySh V}
variable {P : PLRingSh S} {P' : PLRingSh T} {P'' : PLRingSh V}
variable {f : B.res.Hom P} {f' : B'.res.Hom P'} {f'' : B''.res.Hom P''}
variable {g g₂ : Geom T S} {g' : Geom V T}
variable {L L' L'' : ℕ∞}

namespace U

/-! ## Functoriality -/

section
variable (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g)
variable (h : p.pre f = b.res.post f')

variable {b p} in
lemma square_app (h : p.pre f = b.res.post f') (z) :
    (p.stalk z).comp (f.stalk (g z)) = (f'.stalk z).comp (b.app z).res :=
  PLRingSh.Map.congr_stalk h z

/-- Functoriality in a commuting square. -/
def map (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g)
    (h : p.pre f = b.res.post f') :
    Map g (B.U L f) (B'.U L' f') :=
  let d : UData g f (B'.U L' f') := {
    base := b.post (base L' f')
    residue := p.post (residue L' f')
    comm := PLRingSh.Map.ext_stalk fun z =>
      ((Tray.U.data L' (f'.stalk z)).pull _ _ (square_app h z)).comm
    x z a := x L' f' z ((p.stalk z).ring a)
    m z a := m L' f' z ((p.stalk z).map a)
    red_x _ _ := red_x ..
    red_m _ _ := red_m ..
    map_x := (x_regular ..).comp p.ring.good
    map_m := (m_regular ..).comp p.log.good
  }
  (lift d ((level _ _).mono hle)).copyApp (fun z => Tray.U.map hle _ _ (square_app h z))
    (fun z => Tray.U.unique (d.app z) _ _ (Tray.U.map_data hle _ _ (square_app h z)))

lemma map_app (z) :
    (map hle b p h).app z = Tray.U.map hle (b.app z) (p.stalk z) (square_app h z) := rfl

lemma map_base :
    (map hle b p h).pre (base L f) = b.post (base L' f') :=
  Map.ext <| fun z => Tray.U.map_base hle _ _ (square_app h z)

lemma map_residue :
    (map hle b p h).res.pre (residue L f) = p.post (residue L' f') :=
  PLRingSh.Map.ext_stalk <| fun z => Tray.U.map_residue hle _ _ (square_app h z)

lemma map_x (z a) :
    ((map hle b p h).app z).f0 (x L f (g z) a) =
      x L' f' z ((p.stalk z).ring a) :=
  Tray.U.map_x hle _ _ (square_app h z) a

lemma map_m (z a) :
    ((map hle b p h).app z).map (m L f (g z) a) =
      m L' f' z ((p.stalk z).map a) :=
  Tray.U.map_m hle _ _ (square_app h z) a

variable {b p} in
lemma square_app' (h : p.pre f = b.res.post f') (z z') (e : g z = z') :
    (p.stalk' z z' e).comp (f.stalk z') = (f'.stalk z).comp (b.app' z z' e).res := by
  subst z'
  exact square_app h z

lemma map_app' (z z') (e : g z = z') :
    (map hle b p h).app' z z' e =
      Tray.U.map hle _ _ (square_app' h z z' e) := by
  subst z'
  rfl
end

lemma map_isIso (L : ℕ∞) (b : Map g B B') (p : P.Map P' g) (h : p.pre f = b.res.post f')
    (hb : b.IsIso) (hp : p.IsIso) :
    (map (le_refl L) b p h).IsIso :=
  fun z => Tray.U.map_isIso L _ _ (square_app h z) (hb z) (hp z)

lemma square_id (f : B.res.Hom P) :
    (PLRingSh.Map.id P).pre f = (Map.id B).res.post f := by
  rw [Map.id_res]
  rfl

lemma map_id (L : ℕ∞) (f : B.res.Hom P) :
    map (le_refl L) (.id B) (.id P) (square_id f) = .id _ :=
  Map.ext <| fun z => Tray.U.map_id L (f.stalk z)

lemma square_comp {b : Map g B B'} {p : P.Map P' g}
    {b' : Map g' B' B''} {p' : P'.Map P'' g'}
    (h : p.pre f = b.res.post f') (h' : p'.pre f' = b'.res.post f'') :
    (p'.comp p).pre f = (b'.comp b).res.post f'' :=
  PLRingSh.Map.ext_stalk <| fun z => Tray.U.square_comp
    (square_app h (g' z)) (square_app h' z)

lemma comp_map
    (hle' : L'' ≤ L') (b' : Map g' B' B'') (p' : P'.Map P'' g')
    (h' : p'.pre f' = b'.res.post f'')
    (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g) (h : p.pre f = b.res.post f') :
    (map hle' b' p' h').comp (map hle b p h) =
      map (hle'.trans hle) (b'.comp b) (p'.comp p) (square_comp h h') :=
  Map.ext <| fun z => Tray.U.comp_map
    hle' _ _ (square_app h' z) hle _ _ (square_app h (g' z))

lemma map_congr {hle : L' ≤ L} {b b₂ : Map g B B'} {p p₂ : P.Map P' g}
    {h : p.pre f = b.res.post f'} {h₂ : p₂.pre f = b₂.res.post f'}
    (hb : b = b₂) (hp : p = p₂) :
    map hle b p h = map hle b₂ p₂ h₂ := by
  subst b₂ p₂
  rfl

lemma map_arrow_congr {hle : L' ≤ L}
    {b : Map g B B'} {p : P.Map P' g} {b₂ : Map g₂ B B'} {p₂ : P.Map P' g₂}
    {h : p.pre f = b.res.post f'} {h₂ : p₂.pre f = b₂.res.post f'}
    (hb : b.arrow = b₂.arrow) (hp : p.arrow = p₂.arrow) :
    (map hle b p h).arrow = (map hle b₂ p₂ h₂).arrow := by
  have : g = g₂ := congrArg Arrow.base hb
  subst g₂
  rw [Map.arrow_inj] at hb ⊢
  exact map_congr hb (PLRingSh.Map.arrow_injective hp)

abbrev shorter (hle : L' ≤ L) (f : B.res.Hom P) :
    (B.U L f).Hom (B.U L' f) :=
  map hle _ _ (square_id f)

lemma shorter_refl (L : ℕ∞) (f : B.res.Hom P) : shorter (le_refl L) f = .id _ :=
  map_id L f

lemma map_shorter (hle' : L'' ≤ L') (b : Map g B B') (p : P.Map P' g)
    (h : p.pre f = b.res.post f') (hle : L' ≤ L) :
    (map hle' b p h).pre (shorter hle f) = map (hle'.trans hle) b p h :=
  Map.ext <| fun z => Tray.U.map_shorter hle' _ _ (square_app h z) hle

lemma shorter_map (hle' : L'' ≤ L') (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g)
    (h : p.pre f = b.res.post f') :
    (map hle b p h).post (shorter hle' f') = map (hle'.trans hle) b p h :=
  Map.ext <| fun z => Tray.U.shorter_map hle' hle _ _ (square_app h z)

lemma lift_shorter (hle : L' ≤ L) (d : UData g f B') (ha : B'.At L') :
    (lift d ha).pre (shorter hle f) = lift d (ha.mono hle) :=
  Map.ext <| fun z => Tray.U.lift_shorter hle (d.app z) (ha z)

lemma shorter_cancel (hle : L' ≤ L) {φ ψ : Map g (B.U L' f) B'} :
    φ.pre (shorter hle f) = ψ.pre (shorter hle f) ↔ φ = ψ :=
  ⟨fun h => Map.ext <| fun z => (Tray.U.shorter_cancel hle).mp (Map.congr_app h z),
    fun h => h ▸ rfl⟩

lemma shorter_lifts (hle : L' ≤ L) (ha : B'.At L') (φ : Map g (B.U L f) B') :
    ∃ ψ : Map g (B.U L' f) B', ψ.pre (shorter hle f) = φ :=
  ⟨lift (ofMap φ) ha, by rw [lift_shorter, lift_ofMap]⟩

end U

/-! ## Plus -/

abbrev plus (B : TraySh S) (L : ℕ∞) : TraySh S := B.U L (.id _)

abbrev plusBase (B : TraySh S) (L : ℕ∞) : B.Hom (B.plus L) := U.base L _

lemma plus_level (B : TraySh S) (L : ℕ∞) : (B.plus L).At L := U.level L _

lemma plusBase_res (B : TraySh S) (L : ℕ∞) :
    (B.plusBase L).res = U.residue L (.id B.res) :=
  (U.comm L (.id B.res)).symm

namespace Map

abbrev plus (φ : Map g B B') (hle : L' ≤ L) :
    Map g (B.plus L) (B'.plus L') :=
  U.map hle φ φ.res rfl

lemma plus_base (φ : Map g B B') (hle : L' ≤ L) :
    (φ.plus hle).pre (B.plusBase L) = φ.post (B'.plusBase L') :=
  U.map_base ..

lemma plus_shorter (B : TraySh S) (hle : L' ≤ L) :
    (id B).plus hle = U.shorter hle (.id B.res) :=
  U.map_congr rfl id_res

lemma plus_id (B : TraySh S) (L : ℕ∞) :
    (id B).plus (le_refl L) = .id _ := by
  rw [plus_shorter, U.shorter_refl]

lemma plus_comp (ψ : Map g' B' B'') (φ : Map g B B') (hle' : L'' ≤ L') (hle : L' ≤ L) :
    (ψ.comp φ).plus (hle'.trans hle) = (ψ.plus hle').comp (φ.plus hle) := by
  unfold plus
  erw [U.comp_map]
  exact U.map_congr rfl (comp_res ..)

lemma plus_congr {φ : Map g B B'} {ψ : Map g₂ B B'}
    (h : φ.arrow = ψ.arrow) (hle : L' ≤ L) :
    (φ.plus hle).arrow = (ψ.plus hle).arrow :=
  U.map_arrow_congr h (congr_res h)

lemma IsIso.plus {φ : Map g B B'} (h : φ.IsIso) (L : ℕ∞) :
    (φ.plus (le_refl L)).IsIso :=
  U.map_isIso L _ _ _ h h.res

@[implicit_reducible]
def ubase (φ : Map g B B') : UBase g (.id B.res) B' :=
  ⟨φ, φ.res, rfl⟩

end Map

/-! ## Evaluation -/

namespace U

abbrev eval (L : ℕ∞) (d : UBase g f B') :
    Map g (B.U L f) (B'.plus L) :=
  map le_rfl d.base d.residue d.comm

lemma eval_app (L : ℕ∞) (d : UBase g f B') (z) :
    (eval L d).app z = Tray.U.eval L (d.app z) := rfl

lemma eval_base (L : ℕ∞) (d : UBase g f B') :
    (eval L d).pre (base L f) = d.base.post (B'.plusBase L) :=
  map_base ..

lemma eval_residue (L : ℕ∞) (d : UBase g f B') :
    (eval L d).res.pre (residue L f) = d.residue.post (B'.plusBase L).res := by
  rw [plusBase_res]
  exact map_residue ..

variable {D : TraySh V} {E : TraySh W}
variable {i : Geom V S} {j : Geom W T} {k : Geom W V}

lemma eval_naturality (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g)
    (h : p.pre f = b.res.post f') (φ : Map k D E)
    (d : UBase i f D) (e : UBase j f' E)
    (hb : φ.arrow.comp d.base.arrow = e.base.arrow.comp b.arrow)
    (hr : φ.res.arrow.comp d.residue.arrow = e.residue.arrow.comp p.arrow) :
    (φ.plus hle).arrow.comp (eval L d).arrow =
      (eval L' e).arrow.comp (map hle b p h).arrow := by
  unfold Map.plus eval
  erw [← Map.comp_arrow, ← Map.comp_arrow, comp_map, comp_map]
  exact map_arrow_congr hb hr

end U

/-! ## Direct evaluation -/

/-- Zero PD ideal. -/
def Dry (B : TraySh S) : Prop := ∀ z, (B.stalk z).J = ⊥

lemma Dry.red_isIso (h : B.Dry) : B.red.IsIso := B.red_isIso h

namespace U

lemma ext_J (h : B'.Dry) {φ ψ : Map g (B.U L f) B'}
    (hb : φ.pre (base L f) = ψ.pre (base L f))
    (hr : φ.res.pre (residue L f) = ψ.res.pre (residue L f)) :
    φ = ψ :=
  Map.ext fun z => Tray.U.ext_J (h z)
    (Tray.UBase.ext (Map.congr_app hb z) (PLRingSh.Map.congr_stalk hr z))

/-- Direct evaluation if J is zero. -/
def directEval (d : UBase g f B') (ha : B'.At L) (h : B'.Dry) :
    Map g (B.U L f) B' :=
  let r := d.residue.post (B'.red.symm h.red_isIso)
  have hr : r.post B'.red = d.residue := by
    change d.residue.post ((B'.red.symm h.red_isIso).post B'.red) = _
    rw [PLRingSh.Map.symm_post]
    rfl
  let e : UData g f B' := {
    toUBase := d
    x z := (r.stalk z).ring
    m z := (r.stalk z).map
    red_x z := PLRing.Hom.congr_ring (PLRingSh.Map.congr_stalk hr z)
    red_m z := PLRing.Hom.congr_map (PLRingSh.Map.congr_stalk hr z)
    map_x := r.ring.good
    map_m := r.log.good
  }
  (lift e ha).copyApp (fun z => Tray.U.directEval (d.app z) (ha z) (h z))
    (fun z => (Tray.U.lift_directEval (ha z) (h z) (e.app z)).symm)

section
variable (d : UBase g f B') (ha : B'.At L) (h : B'.Dry)

lemma directEval_app (z) :
    (directEval d ha h).app z = Tray.U.directEval (d.app z) (ha z) (h z) := rfl

lemma directEval_base : (directEval d ha h).pre (base L f) = d.base :=
  Map.ext <| fun z => Tray.U.directEval_base (d.app z) (ha z) (h z)

lemma directEval_residue : (directEval d ha h).res.pre (residue L f) = d.residue :=
  PLRingSh.Map.ext_stalk <| fun z => Tray.U.directEval_residue (d.app z) (ha z) (h z)

lemma lift_directEval (d : UData g f B') :
    lift d ha = directEval d.toUBase ha h :=
  Map.ext <| fun z => Tray.U.lift_directEval (ha z) (h z) (d.app z)

end

lemma ext_arrow_J (h : B'.Dry) {φ ψ : (B.U L f).Arrow B'}
    (hb : φ.comp (base L f).arrow = ψ.comp (base L f).arrow)
    (hr : φ.res.comp (residue L f).arrow = ψ.res.comp (residue L f).arrow) :
    φ = ψ := by
  suffices ∀ {g g₂ : Geom T S} {φ : Map g (B.U L f) B'} {ψ : Map g₂ (B.U L f) B'},
      φ.arrow.comp (base L f).arrow = ψ.arrow.comp (base L f).arrow →
      φ.res.arrow.comp (residue L f).arrow = ψ.res.arrow.comp (residue L f).arrow →
      φ.arrow = ψ.arrow from this (φ := φ.toMap) (ψ := ψ.toMap) hb hr
  intro g g₂ u v hu hv
  rw [← Map.pre_arrow, ← Map.pre_arrow] at hu
  have : g = g₂ := congrArg Arrow.base hu
  subst g₂
  rw [Map.arrow_inj] at hu ⊢
  rw [← PLRingSh.Map.pre_arrow, ← PLRingSh.Map.pre_arrow, PLRingSh.Map.arrow_inj] at hv
  exact ext_J h hu hv

variable {D : TraySh V} {E : TraySh W}
variable {i : Geom V S} {j : Geom W T} {k : Geom W V}

lemma directEval_naturality (hle : L' ≤ L) (b : Map g B B') (p : P.Map P' g)
    (c : p.pre f = b.res.post f') (φ : Map k D E)
    (d : UBase i f D) (e : UBase j f' E)
    (ha : D.At L) (h : D.Dry) (ha' : E.At L') (h' : E.Dry)
    (hb : φ.arrow.comp d.base.arrow = e.base.arrow.comp b.arrow)
    (hr : φ.res.arrow.comp d.residue.arrow = e.residue.arrow.comp p.arrow) :
    φ.arrow.comp (directEval d ha h).arrow =
      (directEval e ha' h').arrow.comp (map hle b p c).arrow := by
  apply ext_arrow_J h'
  · rw [Arrow.comp_assoc, Arrow.comp_assoc, ← Map.pre_arrow, directEval_base, hb,
      ← Map.pre_arrow, map_base, Map.post_arrow, ← Arrow.comp_assoc, ← Map.pre_arrow,
      directEval_base]
  · rw [Arrow.comp_res, Arrow.comp_res]
    simp only [Map.arrow_res]
    rw [PLRingSh.Arrow.comp_assoc, PLRingSh.Arrow.comp_assoc, ← PLRingSh.Map.pre_arrow,
      directEval_residue, hr, ← PLRingSh.Map.pre_arrow, map_residue,
      PLRingSh.Map.post_arrow, ← PLRingSh.Arrow.comp_assoc,
      ← PLRingSh.Map.pre_arrow, directEval_residue]

end U

lemma plusBase_cancel (k : B'.Dry) {φ ψ : Map g (B.plus L) B'} :
    φ.pre (B.plusBase L) = ψ.pre (B.plusBase L) ↔ φ = ψ :=
  ⟨fun e => Map.ext <| fun z => (Tray.plusBase_cancel (k z)).mp (Map.congr_app e z),
    fun e => e ▸ rfl⟩

abbrev plusRetract (B : TraySh S) (ha : B.At L) (h : B.Dry) :
    (B.plus L).Hom B :=
  U.directEval (Map.id B).ubase ha h

lemma plusRetract_base (ha : B.At L) (h : B.Dry) :
    (B.plusRetract ha h).pre (B.plusBase L) = .id _ :=
  U.directEval_base ..

lemma plusRetract_natural (hle : L' ≤ L) (φ : Map g B B')
    (ha : B.At L) (h : B.Dry) (ha' : B'.At L') (h' : B'.Dry) :
    φ.pre (B.plusRetract ha h) = (φ.plus hle).post (B'.plusRetract ha' h') :=
  Map.ext <| fun z =>
    Tray.plusRetract_natural hle (φ.app z)
      (ha (g z)) (h (g z)) (ha' z) (h' z)

lemma plusRetract_eval (d : UBase g f B') (ha : B'.At L) (h : B'.Dry) :
    (U.eval L d).post (B'.plusRetract ha h) = U.directEval d ha h :=
  Map.ext <| fun z => Tray.plusRetract_eval (d.app z) (ha z) (h z)

end TraySh

/-! # Diagram version -/

namespace TrayCoeffs
open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]

variable {S T V W : Sites J} {B : TrayCoeffs S} {B' : TrayCoeffs T} {B'' : TrayCoeffs V}
variable {P : PLRingCoeffs S} {P' : PLRingCoeffs T} {P'' : PLRingCoeffs V}
variable {L L' L'' : ℕ∞}
variable {f : B.res.Hom P} {f' : B'.res.Hom P'} {f'' : B''.res.Hom P''}
variable {g g₂ : T.Map S} {g' : V.Map T}

lemma Map.comm' (u : Map g B B') {i j} (a : i ⟶ j) (p)
    (e : S.map a (g.app i p) = g.app j (T.map a p)) :
    ((B'.move a).app p).comp ((u.app j).app (T.map a p)) =
      ((u.app i).app p).comp ((B.move a).app' _ _ e) := by
  have h : ((B'.move a).comp (u.app j)).arrow = ((u.app i).comp (B.move a)).arrow :=
    u.naturality a
  rw [← TraySh.Map.app'_rfl (u.app i), ← TraySh.Map.comp_app']
  exact TraySh.Map.congr_app' h p _ rfl e

def Map.ofComm (u : ∀ i, TraySh.Map (g.app i) (B.obj i) (B'.obj i))
    (h : ∀ {i j} (a : i ⟶ j) p (e : S.map a (g.app i p) = g.app j (T.map a p)),
      ((B'.move a).app p).comp ((u j).app (T.map a p)) =
        ((u i).app p).comp ((B.move a).app' _ _ e)) : Map g B B' where
  app := u
  naturality {i j} a := by
    rw [← TraySh.Map.comp_arrow, ← TraySh.Map.comp_arrow]
    apply TraySh.Map.arrow_ext' (g.naturality a).symm
    intro p q e e'
    subst q
    exact (h a p e').trans (TraySh.Map.comp_app' (u i) (B.move a) p _ _ rfl e').symm
section
variable {D : TrayCoeffs T}

/-- Compatible maps to another tray and its residue. -/
@[ext]
structure UBase (g : T.Map S) (f : B.res.Hom P) (D : TrayCoeffs T) where
  base : Map g B D
  residue : PLRingCoeffs.Map g P D.res
  comm : residue.pre f = base.res

namespace UBase

@[implicit_reducible]
def app (d : UBase g f D) (p) :
    TraySh.UBase (g.app p) (f.app p) (D.obj p) where
  base := d.base.app p
  residue := d.residue.app p
  comm := congrArg (fun w => w.app p) d.comm

lemma app_base (d : UBase g f D) (p) : (d.app p).base = d.base.app p := rfl

lemma app_residue (d : UBase g f D) (p) : (d.app p).residue = d.residue.app p := rfl

lemma ext_app {d e : UBase g f D} (h : ∀ p, d.app p = e.app p) : d = e :=
  UBase.ext
    (Map.ext <| funext fun p => congrArg TraySh.UBase.base (h p))
    (PLRingCoeffs.Map.ext <| funext fun p =>
      congrArg TraySh.UBase.residue (h p))

end UBase

/-- Evaluation data including representatives. -/
structure UData (g : T.Map S) (f : B.res.Hom P) (D : TrayCoeffs T)
    extends UBase g f D where
  x (i) (p) : ((P.obj i).stalk (g.app i p)).A → ((D.obj i).stalk p).deg0
  m (i) (p) : ((P.obj i).stalk (g.app i p)).M → ((D.obj i).stalk p).log.M
  red_x (i) (p a) : ((D.obj i).stalk p).red0 (x i p a) = ((residue.app i).stalk p).ring a
  red_m (i) (p a) : ((D.obj i).stalk p).redM (m i p a) = ((residue.app i).stalk p).map a
  map_x (i) : ((g.app i).pullSheets (P.obj i).A.sheets).Map (D.obj i).src.A.sheets (x i)
  map_m (i) : ((g.app i).pullSheets (P.obj i).log.sheets).Map (D.obj i).mon (m i)
  naturality_x {i j} (a : i ⟶ j) (p)
      (e : S.map a (g.app i p) = g.app j (T.map a p)) (r) :
    ((D.move a).app p).f0 (x j (T.map a p) r) =
      x i p (((P.move a).stalk' _ _ e).ring r)
  naturality_m {i j} (a : i ⟶ j) (p)
      (e : S.map a (g.app i p) = g.app j (T.map a p)) (r) :
    ((D.move a).app p).map (m j (T.map a p) r) =
      m i p (((P.move a).stalk' _ _ e).map r)

namespace UData

@[implicit_reducible]
def app (d : UData g f D) (p) :
    TraySh.UData (g.app p) (f.app p) (D.obj p) where
  toUBase := d.toUBase.app p
  x := d.x p
  m := d.m p
  red_x := d.red_x p
  red_m := d.red_m p
  map_x := d.map_x p
  map_m := d.map_m p

lemma app_base (d : UData g f D) (p) : (d.app p).base = d.base.app p := rfl

lemma app_residue (d : UData g f D) (p) : (d.app p).residue = d.residue.app p := rfl

lemma app_x (d : UData g f D) (p) : (d.app p).x = d.x p := rfl

lemma app_m (d : UData g f D) (p) : (d.app p).m = d.m p := rfl

lemma ext_app {d e : UData g f D} (h : ∀ p, d.app p = e.app p) : d = e := by
  have b : d.toUBase = e.toUBase :=
    UBase.ext_app fun p => congrArg TraySh.UData.toUBase (h p)
  have hx : d.x = e.x := funext fun p => congrArg TraySh.UData.x (h p)
  have hm : d.m = e.m := funext fun p => congrArg TraySh.UData.m (h p)
  cases d; cases e; cases b; cases hx; cases hm; rfl

@[ext]
lemma ext {d e : UData g f D} (hb : d.base = e.base)
    (hx : ∀ i p a, d.x i p a = e.x i p a)
    (hm : ∀ i p a, d.m i p a = e.m i p a) :
    d = e :=
  ext_app fun p => TraySh.UData.ext (Map.congr_app hb p) (hx p) (hm p)

end UData

lemma uSquare (f : B.res.Hom P) {i j} (a : i ⟶ j) :
    (P.move a).pre (f.app j) = (B.move a).res.post (f.app i) :=
  PLRingSh.Map.ext_stalk (f.comm a)

/-- Universal tray for diagrams. -/
@[implicit_reducible]
def U (B : TrayCoeffs S) (L : ℕ∞) {P : PLRingCoeffs S} (f : B.res.Hom P) :
    TrayCoeffs S where
  obj i := (B.obj i).U L (f.app i)
  move a := TraySh.U.map le_rfl _ _ (uSquare f a)
  move_id i :=
    (TraySh.U.map_arrow_congr (h₂ := TraySh.U.square_id (f.app i))
      (B.move_id i) (P.move_id i)).trans
        (congrArg TraySh.Map.arrow (TraySh.U.map_id L (f.app i)))
  move_comp a b := by
    rw [← TraySh.Map.comp_arrow, TraySh.U.comp_map]
    exact TraySh.U.map_arrow_congr (B.move_comp a b) (P.move_comp a b)

namespace U

variable (L f)

lemma obj (i) : (B.U L f).obj i = (B.obj i).U L (f.app i) := rfl

lemma move {i j} (a : i ⟶ j) :
    (B.U L f).move a = TraySh.U.map le_rfl _ _ (uSquare f a) := rfl

lemma level : (B.U L f).At L := fun i => TraySh.U.level L (f.app i)

def base : B.Hom (B.U L f) :=
  vertical (fun i => TraySh.U.base L (f.app i))
    (fun _ _ => Tray.U.map_base ..)

def residue : P.Hom (B.U L f).res :=
  PLRingCoeffs.vertical (fun i => TraySh.U.residue L (f.app i))
    (fun _ _ => Tray.U.map_residue ..)

def x (i p) : ((P.obj i).stalk p).A → (((B.U L f).obj i).stalk p).deg0 :=
  TraySh.U.x L (f.app i) p

def m (i p) : ((P.obj i).stalk p).M → (((B.U L f).obj i).stalk p).log.M :=
  TraySh.U.m L (f.app i) p

lemma base_app (p) : (base L f).app p = TraySh.U.base L (f.app p) := rfl

lemma residue_app (p) : (residue L f).app p = TraySh.U.residue L (f.app p) := rfl

lemma x_eq (p) : x L f p = TraySh.U.x L (f.app p) := rfl

lemma m_eq (p) : m L f p = TraySh.U.m L (f.app p) := rfl

lemma comm : (residue L f).pre f = (base L f).res :=
  PLRingCoeffs.Map.ext <| funext fun p => TraySh.U.comm L (f.app p)

lemma red_x (i) (p a) :
    (((B.U L f).obj i).stalk p).red0 (x L f i p a) =
      (((residue L f).app i).stalk p).ring a :=
  TraySh.U.red_x ..

lemma red_m (i) (p a) :
    (((B.U L f).obj i).stalk p).redM (m L f i p a) =
      (((residue L f).app i).stalk p).map a :=
  TraySh.U.red_m ..

lemma safe (h : B.Safe L) : (B.U L f).Safe L :=
  (base L f).safe h

@[implicit_reducible]
def under : UBase (.id S) f (B.U L f) := ⟨base L f, residue L f, comm L f⟩

lemma under_app (p) : (under L f).app p = TraySh.U.under L (f.app p) := rfl

@[implicit_reducible]
def data : UData (.id S) f (B.U L f) where
  toUBase := under L f
  x := x L f
  m := m L f
  red_x := red_x L f
  red_m := red_m L f
  map_x i := (TraySh.U.data L (f.app i)).map_x
  map_m i := (TraySh.U.data L (f.app i)).map_m
  naturality_x _ _ _ _ := Tray.U.map_x ..
  naturality_m _ _ _ _ := Tray.U.map_m ..

lemma data_app (p) : (data L f).app p = TraySh.U.data L (f.app p) := rfl

@[simp] lemma under_base : (under L f).base = base L f := rfl

@[simp] lemma under_residue : (under L f).residue = residue L f := rfl

@[simp] lemma data_toUBase : (data L f).toUBase = under L f := rfl

@[simp] lemma data_x : (data L f).x = x L f := rfl

@[simp] lemma data_m : (data L f).m = m L f := rfl

variable {L f}

def lift (d : UData g f D) (ha : D.At L) : Map g (B.U L f) D :=
  .ofComm (fun i => TraySh.U.lift (d.app i) (ha i)) (by
    intro i j a p e
    rw [move, TraySh.U.map_app', TraySh.U.lift_app, TraySh.U.lift_app]
    apply Tray.U.lift_naturality
    exact Tray.UData.ext (d.base.comm' a p e) (d.naturality_x a p e) (d.naturality_m a p e))

lemma ext {φ ψ : Map g (B.U L f) D}
    (hb : φ.pre (base L f) = ψ.pre (base L f))
    (hx : ∀ i p a,
      ((φ.app i).app p).f0 (x L f i (g.app i p) a) = ((ψ.app i).app p).f0 (x L f i (g.app i p) a))
    (hm : ∀ i p a,
      ((φ.app i).app p).map (m L f i (g.app i p) a) =
        ((ψ.app i).app p).map (m L f i (g.app i p) a)) :
    φ = ψ :=
  Map.ext <| funext fun p => TraySh.U.ext (Map.congr_app hb p) (hx p) (hm p)

section
variable (d : UData g f D) (ha : D.At L)

lemma lift_app (p) : (lift d ha).app p = TraySh.U.lift (d.app p) (ha p) := rfl

@[simp] lemma lift_base : (lift d ha).pre (base L f) = d.base :=
  Map.ext <| funext fun p => TraySh.U.lift_base (d.app p) (ha p)

@[simp] lemma lift_residue : (lift d ha).res.pre (residue L f) = d.residue :=
  PLRingCoeffs.Map.ext <| funext fun p => TraySh.U.lift_residue (d.app p) (ha p)

lemma lift_x (i) (p a) :
    (((lift d ha).app i).app p).f0 (x L f i (g.app i p) a) = d.x i p a :=
  TraySh.U.lift_x (d.app i) (ha i) p a

lemma lift_m (i) (p a) :
    (((lift d ha).app i).app p).map (m L f i (g.app i p) a) = d.m i p a :=
  TraySh.U.lift_m (d.app i) (ha i) p a

lemma unique (φ : Map g (B.U L f) D)
    (hb : φ.pre (base L f) = d.base)
    (hx : ∀ i p a, ((φ.app i).app p).f0 (x L f i (g.app i p) a) = d.x i p a)
    (hm : ∀ i p a, ((φ.app i).app p).map (m L f i (g.app i p) a) = d.m i p a) :
    φ = lift d ha :=
  ext (hb.trans (lift_base ..).symm)
    (fun i p a => (hx i p a).trans (lift_x ..).symm)
    (fun i p a => (hm i p a).trans (lift_m ..).symm)

end

@[simp] lemma lift_self : lift (data L f) (level L f) = .id _ :=
  (unique _ _ _ rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)).symm

def ofMap (φ : Map g (B.U L f) D) : UData g f D where
  base := φ.pre (base L f)
  residue := φ.res.pre (residue L f)
  comm := by
    rw [Map.pre_res, ← comm]
    rfl
  x i := (TraySh.U.ofMap (φ.app i)).x
  m i := (TraySh.U.ofMap (φ.app i)).m
  red_x i := (TraySh.U.ofMap (φ.app i)).red_x
  red_m i := (TraySh.U.ofMap (φ.app i)).red_m
  map_x i := (TraySh.U.ofMap (φ.app i)).map_x
  map_m i := (TraySh.U.ofMap (φ.app i)).map_m
  naturality_x {i j} a p e r := by
    have h := φ.comm' a p e
    rw [move, TraySh.U.map_app'] at h
    exact (Tray.Hom.congr_f0 h (x L f j _ r)).trans
      (congrArg ((φ.app i).app p).f0 (Tray.U.map_x ..))
  naturality_m {i j} a p e r := by
    have h := φ.comm' a p e
    rw [move, TraySh.U.map_app'] at h
    exact (Tray.Hom.congr_map h (m L f j _ r)).trans
      (congrArg ((φ.app i).app p).map (Tray.U.map_m ..))

lemma ofMap_app (φ : Map g (B.U L f) D) (i) :
    (ofMap φ).app i = TraySh.U.ofMap (φ.app i) := rfl

lemma ofMap_base (φ : Map g (B.U L f) D) :
    (ofMap φ).base = φ.pre (base L f) := rfl

lemma ofMap_residue (φ : Map g (B.U L f) D) :
    (ofMap φ).residue = φ.res.pre (residue L f) := rfl

lemma ofMap_x (φ : Map g (B.U L f) D) (i) (p a) :
    (ofMap φ).x i p a = ((φ.app i).app p).f0 (x L f i (g.app i p) a) := rfl

lemma ofMap_m (φ : Map g (B.U L f) D) (i) (p a) :
    (ofMap φ).m i p a = ((φ.app i).app p).map (m L f i (g.app i p) a) := rfl

@[simp] lemma ofMap_lift (d : UData g f D) (ha : D.At L) :
    ofMap (lift d ha) = d :=
  UData.ext (lift_base d ha) (lift_x d ha) (lift_m d ha)

@[simp] lemma lift_ofMap (φ : Map g (B.U L f) D) (ha : D.At L) :
    lift (ofMap φ) ha = φ :=
  (unique _ _ _ rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)).symm

/-- Universal property. -/
def liftEquiv (ha : D.At L) : UData g f D ≃ Map g (B.U L f) D where
  toFun d := lift d ha
  invFun := ofMap
  left_inv d := ofMap_lift d ha
  right_inv φ := lift_ofMap φ ha

@[simp] lemma liftEquiv_apply (ha : D.At L) (d : UData g f D) :
    liftEquiv ha d = lift d ha := rfl

@[simp] lemma liftEquiv_symm_apply (ha : D.At L) (φ : Map g (B.U L f) D) :
    (liftEquiv ha).symm φ = ofMap φ := rfl

end U
end

namespace U

/-! ## Functoriality -/

section
variable (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
variable (h : p.pre f = b.res.post f')

variable {b p} in
lemma square_app (h : p.pre f = b.res.post f') (z) :
    (p.app z).pre (f.app z) = (b.app z).res.post (f'.app z) :=
  congrArg (fun w => w.app z) h

def map (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f') :
    Map g (B.U L f) (B'.U L' f') where
  app i := TraySh.U.map hle _ _ (square_app h i)
  naturality a := by
    rw [move, move, ← TraySh.Map.comp_arrow, ← TraySh.Map.comp_arrow,
      TraySh.U.comp_map, TraySh.U.comp_map]
    exact TraySh.U.map_arrow_congr (b.naturality a) (p.naturality a)

lemma map_app (z) :
    (map hle b p h).app z = TraySh.U.map hle (b.app z) (p.app z) (square_app h z) := rfl

lemma map_base :
    (map hle b p h).pre (base L f) = b.post (base L' f') :=
  Map.ext <| funext fun z => TraySh.U.map_base hle _ _ (square_app h z)

lemma map_residue :
    (map hle b p h).res.pre (residue L f) = p.post (residue L' f') :=
  PLRingCoeffs.Map.ext <| funext fun z => TraySh.U.map_residue hle _ _ (square_app h z)

lemma map_x (i) (z a) :
    (((map hle b p h).app i).app z).f0 (x L f i (g.app i z) a) =
      x L' f' i z (((p.app i).stalk z).ring a) :=
  TraySh.U.map_x hle _ _ (square_app h i) z a

lemma map_m (i) (z a) :
    (((map hle b p h).app i).app z).map (m L f i (g.app i z) a) =
      m L' f' i z (((p.app i).stalk z).map a) :=
  TraySh.U.map_m hle _ _ (square_app h i) z a

end

lemma map_isIso (L : ℕ∞) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f')
    (hb : b.IsIso) (hp : p.IsIso) :
    (map (le_refl L) b p h).IsIso :=
  fun z => TraySh.U.map_isIso L _ _ (square_app h z) (hb z) (hp z)

lemma square_id (f : B.res.Hom P) :
    (PLRingCoeffs.Map.id P).pre f = (Map.id B).res.post f := by
  rw [Map.id_res]
  rfl

lemma map_id (L : ℕ∞) (f : B.res.Hom P) :
    map (le_refl L) (.id B) (.id P) (square_id f) = .id _ :=
  Map.ext <| funext fun z => TraySh.U.map_id L (f.app z)

lemma square_comp {b : Map g B B'} {p : PLRingCoeffs.Map g P P'}
    {b' : Map g' B' B''} {p' : PLRingCoeffs.Map g' P' P''}
    (h : p.pre f = b.res.post f') (h' : p'.pre f' = b'.res.post f'') :
    (p'.comp p).pre f = (b'.comp b).res.post f'' :=
  PLRingCoeffs.Map.ext <| funext fun z => TraySh.U.square_comp
    (square_app h z) (square_app h' z)

lemma comp_map
    (hle' : L'' ≤ L') (b' : Map g' B' B'') (p' : PLRingCoeffs.Map g' P' P'')
    (h' : p'.pre f' = b'.res.post f'')
    (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P') (h : p.pre f = b.res.post f') :
    (map hle' b' p' h').comp (map hle b p h) =
      map (hle'.trans hle) (b'.comp b) (p'.comp p) (square_comp h h') :=
  Map.ext <| funext fun z => TraySh.U.comp_map
    hle' _ _ (square_app h' z) hle _ _ (square_app h z)

lemma map_congr {hle : L' ≤ L} {b b₂ : Map g B B'} {p p₂ : PLRingCoeffs.Map g P P'}
    {h : p.pre f = b.res.post f'} {h₂ : p₂.pre f = b₂.res.post f'}
    (hb : b = b₂) (hp : p = p₂) :
    map hle b p h = map hle b₂ p₂ h₂ := by
  subst b₂ p₂
  rfl

lemma map_arrow_congr {hle : L' ≤ L}
    {b : Map g B B'} {p : PLRingCoeffs.Map g P P'}
    {b₂ : Map g₂ B B'} {p₂ : PLRingCoeffs.Map g₂ P P'}
    {h : p.pre f = b.res.post f'} {h₂ : p₂.pre f = b₂.res.post f'}
    (hb : b.arrow = b₂.arrow) (hp : p.arrow = p₂.arrow) :
    (map hle b p h).arrow = (map hle b₂ p₂ h₂).arrow := by
  have : g = g₂ := congrArg Arrow.base hb
  subst g₂
  rw [Map.arrow_inj] at hb ⊢
  exact map_congr hb (PLRingCoeffs.Map.arrow_injective hp)

abbrev shorter (hle : L' ≤ L) (f : B.res.Hom P) :
    (B.U L f).Hom (B.U L' f) :=
  map hle _ _ (square_id f)

lemma shorter_refl (L : ℕ∞) (f : B.res.Hom P) : shorter (le_refl L) f = .id _ :=
  map_id L f

lemma map_shorter (hle' : L'' ≤ L') (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f') (hle : L' ≤ L) :
    (map hle' b p h).pre (shorter hle f) = map (hle'.trans hle) b p h :=
  Map.ext <| funext fun z => TraySh.U.map_shorter hle' _ _ (square_app h z) hle

lemma shorter_map (hle' : L'' ≤ L') (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f') :
    (map hle b p h).post (shorter hle' f') = map (hle'.trans hle) b p h :=
  Map.ext <| funext fun z => TraySh.U.shorter_map hle' hle _ _ (square_app h z)

lemma lift_shorter (hle : L' ≤ L) (d : UData g f B') (ha : B'.At L') :
    (lift d ha).pre (shorter hle f) = lift d (ha.mono hle) :=
  Map.ext <| funext fun z => TraySh.U.lift_shorter hle (d.app z) (ha z)

lemma shorter_cancel (hle : L' ≤ L) {φ ψ : Map g (B.U L' f) B'} :
    φ.pre (shorter hle f) = ψ.pre (shorter hle f) ↔ φ = ψ :=
  ⟨fun h => Map.ext <| funext fun z => (TraySh.U.shorter_cancel hle).mp (Map.congr_app h z),
    fun h => h ▸ rfl⟩

lemma shorter_lifts (hle : L' ≤ L) (ha : B'.At L') (φ : Map g (B.U L f) B') :
    ∃ ψ : Map g (B.U L' f) B', ψ.pre (shorter hle f) = φ :=
  ⟨lift (ofMap φ) ha, by rw [lift_shorter, lift_ofMap]⟩

end U

/-! ## Plus -/

abbrev plus (B : TrayCoeffs S) (L : ℕ∞) : TrayCoeffs S := B.U L (.id _)

abbrev plusBase (B : TrayCoeffs S) (L : ℕ∞) : B.Hom (B.plus L) := U.base L _

lemma plus_level (B : TrayCoeffs S) (L : ℕ∞) : (B.plus L).At L := U.level L _

lemma plusBase_res (B : TrayCoeffs S) (L : ℕ∞) :
    (B.plusBase L).res = U.residue L (.id B.res) :=
  (U.comm L (.id B.res)).symm

namespace Map

abbrev plus (φ : Map g B B') (hle : L' ≤ L) :
    Map g (B.plus L) (B'.plus L') :=
  U.map hle φ φ.res rfl

lemma plus_base (φ : Map g B B') (hle : L' ≤ L) :
    (φ.plus hle).pre (B.plusBase L) = φ.post (B'.plusBase L') :=
  U.map_base ..

lemma plus_shorter (B : TrayCoeffs S) (hle : L' ≤ L) :
    (id B).plus hle = U.shorter hle (.id B.res) :=
  U.map_congr rfl id_res

lemma plus_id (B : TrayCoeffs S) (L : ℕ∞) :
    (id B).plus (le_refl L) = .id _ := by
  rw [plus_shorter, U.shorter_refl]

lemma plus_comp (ψ : Map g' B' B'') (φ : Map g B B') (hle' : L'' ≤ L') (hle : L' ≤ L) :
    (ψ.comp φ).plus (hle'.trans hle) = (ψ.plus hle').comp (φ.plus hle) := by
  unfold plus
  erw [U.comp_map]
  exact U.map_congr rfl (comp_res ..)

lemma plus_congr {φ : Map g B B'} {ψ : Map g₂ B B'}
    (h : φ.arrow = ψ.arrow) (hle : L' ≤ L) :
    (φ.plus hle).arrow = (ψ.plus hle).arrow :=
  U.map_arrow_congr h (congr_res h)

lemma IsIso.plus {φ : Map g B B'} (h : φ.IsIso) (L : ℕ∞) :
    (φ.plus (le_refl L)).IsIso :=
  U.map_isIso L _ _ _ h h.res

@[implicit_reducible]
def ubase (φ : Map g B B') : UBase g (.id B.res) B' :=
  ⟨φ, φ.res, rfl⟩

end Map

/-! ## Evaluation -/

namespace U

abbrev eval (L : ℕ∞) (d : UBase g f B') :
    Map g (B.U L f) (B'.plus L) :=
  map le_rfl d.base d.residue d.comm

lemma eval_app (L : ℕ∞) (d : UBase g f B') (z) :
    (eval L d).app z = TraySh.U.eval L (d.app z) := rfl

lemma eval_base (L : ℕ∞) (d : UBase g f B') :
    (eval L d).pre (base L f) = d.base.post (B'.plusBase L) :=
  map_base ..

lemma eval_residue (L : ℕ∞) (d : UBase g f B') :
    (eval L d).res.pre (residue L f) = d.residue.post (B'.plusBase L).res := by
  rw [plusBase_res]
  exact map_residue ..

variable {D : TrayCoeffs V} {E : TrayCoeffs W}
variable {i : V.Map S} {j : W.Map T} {k : W.Map V}

lemma eval_naturality (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f') (φ : Map k D E)
    (d : UBase i f D) (e : UBase j f' E)
    (hb : φ.arrow.comp d.base.arrow = e.base.arrow.comp b.arrow)
    (hr : φ.res.arrow.comp d.residue.arrow = e.residue.arrow.comp p.arrow) :
    (φ.plus hle).arrow.comp (eval L d).arrow =
      (eval L' e).arrow.comp (map hle b p h).arrow := by
  unfold Map.plus eval
  erw [← Map.comp_arrow, ← Map.comp_arrow, comp_map, comp_map]
  exact map_arrow_congr hb hr

end U

/-! ## Direct evaluation -/

/-- Zero PD ideal. -/
def Dry (B : TrayCoeffs S) : Prop := ∀ z, (B.obj z).Dry

lemma Dry.red_isIso (h : B.Dry) : B.red.IsIso := B.red_isIso h

namespace U

lemma ext_J (h : B'.Dry) {φ ψ : Map g (B.U L f) B'}
    (hb : φ.pre (base L f) = ψ.pre (base L f))
    (hr : φ.res.pre (residue L f) = ψ.res.pre (residue L f)) :
    φ = ψ :=
  Map.ext <| funext fun z => TraySh.U.ext_J (h z) (Map.congr_app hb z)
    (congrArg (fun w => w.app z) hr)

def directEval (d : UBase g f B') (ha : B'.At L) (h : B'.Dry) :
    Map g (B.U L f) B' where
  app i := TraySh.U.directEval (d.app i) (ha i) (h i)
  naturality {i j} a :=
    TraySh.U.directEval_naturality le_rfl _ _ (uSquare f a) (B'.move a)
      (d.app j) (d.app i) (ha j) (h j) (ha i) (h i)
      (d.base.naturality a) (d.residue.naturality a)

section
variable (d : UBase g f B') (ha : B'.At L) (h : B'.Dry)

lemma directEval_app (z) :
    (directEval d ha h).app z = TraySh.U.directEval (d.app z) (ha z) (h z) := rfl

lemma directEval_base : (directEval d ha h).pre (base L f) = d.base :=
  Map.ext <| funext fun z => TraySh.U.directEval_base (d.app z) (ha z) (h z)

lemma directEval_residue : (directEval d ha h).res.pre (residue L f) = d.residue :=
  PLRingCoeffs.Map.ext <| funext fun z => TraySh.U.directEval_residue (d.app z) (ha z) (h z)

lemma lift_directEval (d : UData g f B') :
    lift d ha = directEval d.toUBase ha h :=
  Map.ext <| funext fun z => TraySh.U.lift_directEval (ha z) (h z) (d.app z)

end

lemma ext_arrow_J (h : B'.Dry) {φ ψ : (B.U L f).Arrow B'}
    (hb : φ.comp (base L f).arrow = ψ.comp (base L f).arrow)
    (hr : φ.res.comp (residue L f).arrow = ψ.res.comp (residue L f).arrow) :
    φ = ψ := by
  suffices ∀ {g g₂ : T.Map S} {φ : Map g (B.U L f) B'} {ψ : Map g₂ (B.U L f) B'},
      φ.arrow.comp (base L f).arrow = ψ.arrow.comp (base L f).arrow →
      φ.res.arrow.comp (residue L f).arrow = ψ.res.arrow.comp (residue L f).arrow →
      φ.arrow = ψ.arrow from this (φ := φ.toMap) (ψ := ψ.toMap) hb hr
  intro g g₂ u v hu hv
  rw [← Map.pre_arrow, ← Map.pre_arrow] at hu
  have : g = g₂ := congrArg Arrow.base hu
  subst g₂
  rw [Map.arrow_inj] at hu ⊢
  rw [← PLRingCoeffs.Map.pre_arrow, ← PLRingCoeffs.Map.pre_arrow, PLRingCoeffs.Map.arrow_inj] at hv
  exact ext_J h hu hv

variable {D : TrayCoeffs V} {E : TrayCoeffs W}
variable {i : V.Map S} {j : W.Map T} {k : W.Map V}

lemma directEval_naturality (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (c : p.pre f = b.res.post f') (φ : Map k D E)
    (d : UBase i f D) (e : UBase j f' E)
    (ha : D.At L) (h : D.Dry) (ha' : E.At L') (h' : E.Dry)
    (hb : φ.arrow.comp d.base.arrow = e.base.arrow.comp b.arrow)
    (hr : φ.res.arrow.comp d.residue.arrow = e.residue.arrow.comp p.arrow) :
    φ.arrow.comp (directEval d ha h).arrow =
      (directEval e ha' h').arrow.comp (map hle b p c).arrow := by
  apply ext_arrow_J h'
  · rw [Arrow.comp_assoc, Arrow.comp_assoc, ← Map.pre_arrow, directEval_base, hb,
      ← Map.pre_arrow, map_base, Map.post_arrow, ← Arrow.comp_assoc, ← Map.pre_arrow,
      directEval_base]
  · rw [Arrow.comp_res, Arrow.comp_res]
    simp only [Map.arrow_res]
    rw [PLRingCoeffs.Arrow.comp_assoc, PLRingCoeffs.Arrow.comp_assoc, ← PLRingCoeffs.Map.pre_arrow,
      directEval_residue, hr, ← PLRingCoeffs.Map.pre_arrow, map_residue,
      PLRingCoeffs.Map.post_arrow, ← PLRingCoeffs.Arrow.comp_assoc,
      ← PLRingCoeffs.Map.pre_arrow, directEval_residue]

end U

lemma plusBase_cancel (k : B'.Dry) {φ ψ : Map g (B.plus L) B'} :
    φ.pre (B.plusBase L) = ψ.pre (B.plusBase L) ↔ φ = ψ :=
  ⟨fun e => Map.ext <| funext fun z => (TraySh.plusBase_cancel (k z)).mp (Map.congr_app e z),
    fun e => e ▸ rfl⟩

abbrev plusRetract (B : TrayCoeffs S) (ha : B.At L) (h : B.Dry) :
    (B.plus L).Hom B :=
  U.directEval (Map.id B).ubase ha h

lemma plusRetract_base (ha : B.At L) (h : B.Dry) :
    (B.plusRetract ha h).pre (B.plusBase L) = .id _ :=
  U.directEval_base ..

lemma plusRetract_natural (hle : L' ≤ L) (φ : Map g B B')
    (ha : B.At L) (h : B.Dry) (ha' : B'.At L') (h' : B'.Dry) :
    φ.pre (B.plusRetract ha h) = (φ.plus hle).post (B'.plusRetract ha' h') :=
  Map.ext <| funext fun z =>
    TraySh.plusRetract_natural hle (φ.app z)
      (ha z) (h z) (ha' z) (h' z)

lemma plusRetract_eval (d : UBase g f B') (ha : B'.At L) (h : B'.Dry) :
    (U.eval L d).post (B'.plusRetract ha h) = U.directEval d ha h :=
  Map.ext <| funext fun z => TraySh.plusRetract_eval (d.app z) (ha z) (h z)

/-! ## Reindexing -/

variable (F : I ⥤ J)

abbrev U.reindexInput (f : B.res.Hom P) (F : I ⥤ J) :
    (B.reindex F).res.Hom (P.reindex F) :=
  f.reindex F
def UBase.reindex (d : UBase g f B') :
    UBase (g.pre F) (U.reindexInput f F) (B'.reindex F) where
  base := d.base.reindex F
  residue := d.residue.reindex F
  comm := congrArg (fun w => w.reindex F) d.comm

def UData.reindex (d : UData g f B') :
    UData (g.pre F) (U.reindexInput f F) (B'.reindex F) where
  toUBase := d.toUBase.reindex F
  x i := d.x (F.obj i)
  m i := d.m (F.obj i)
  red_x i := d.red_x (F.obj i)
  red_m i := d.red_m (F.obj i)
  map_x i := d.map_x (F.obj i)
  map_m i := d.map_m (F.obj i)
  naturality_x a := d.naturality_x (F.map a)
  naturality_m a := d.naturality_m (F.map a)

lemma UBase.reindex_app (d : UBase g f B') (i) :
    (d.reindex F).app i = d.app (F.obj i) := rfl

lemma UData.reindex_app (d : UData g f B') (i) :
    (d.reindex F).app i = d.app (F.obj i) := rfl

lemma Dry.reindex (h : B.Dry) : (B.reindex F).Dry := fun i => h (F.obj i)

lemma reindex_U : (B.U L f).reindex F = (B.reindex F).U L (f.reindex F) := rfl

namespace U

lemma reindex_base :
    (base L f).reindex F = base L (reindexInput f F) := rfl

lemma reindex_residue :
    (residue L f).reindex F = residue L (reindexInput f F) := rfl

lemma reindex_lift (d : UData g f B') (ha : B'.At L) :
    (lift d ha).reindex F = lift (d.reindex F) (ha.reindex F) := rfl

lemma square_reindex {b : Map g B B'} {p : PLRingCoeffs.Map g P P'}
    (h : p.pre f = b.res.post f') :
    (p.reindex F).pre (reindexInput f F) = (b.reindex F).res.post (reindexInput f' F) :=
  congrArg (fun w => w.reindex F) h

lemma reindex_map (hle : L' ≤ L) (b : Map g B B') (p : PLRingCoeffs.Map g P P')
    (h : p.pre f = b.res.post f') :
    (map hle b p h).reindex F = map hle (b.reindex F) (p.reindex F) (square_reindex F h) := rfl

lemma reindex_eval (d : UBase g f B') :
    (eval L d).reindex F = eval L (d.reindex F) := rfl

lemma reindex_directEval (d : UBase g f B') (ha : B'.At L) (h : B'.Dry) :
    (directEval d ha h).reindex F = directEval (d.reindex F) (ha.reindex F) (h.reindex F) := rfl

variable {F} {G : I ⥤ J}

lemma square_preMap (f : B.res.Hom P) (η : F ⟶ G) :
    (P.preMap η).pre (reindexInput f G) =
      (B.preMap η).res.post (reindexInput f F) :=
  PLRingCoeffs.Map.ext (funext fun i => uSquare f (η.app i))

lemma preMap (η : F ⟶ G) :
    (B.U L f).preMap η = map (le_refl L) _ _ (square_preMap f η) := rfl

end U
end TrayCoeffs
end OAI.NumberTheory.Transcendence
