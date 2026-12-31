module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneFilmback

/-! # Stamp-switches of abacus rolls through Filmback -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open _root_.CategoryTheory DG

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T] {M : Machine I}

/-- An abacus family, parametrized by the stamp, evaluated on a given subgraph. -/
structure Punch (B : Playbill M D ι) (G : Graph) (T : Type) [SmallCategory T] where
  seeds : G.Map B.seeds
  ruler : Ruler M D T

namespace Punch

variable {B : Playbill M D ι} {G : Graph} (X : Punch B G T)

structure Dot (X : Punch B G T) where
  i : G.Obj
  t : T

inductive Edge : X.Dot → X.Dot → Type
  | nav (i) {t u} (f : t ⟶ u) : Edge ⟨i,t⟩ ⟨i,u⟩
  | stroke {i j} (e : G.edge i j) (t) : Edge ⟨i,t⟩ ⟨j,t⟩

abbrev abacus (a : Stamp M) : Abacus M D T := ⟨a,X.ruler⟩

abbrev placed (a : Stamp M) (r : ℝ) := (X.abacus a).Placed B r X.seeds

abbrev roll (a : Stamp M) := ((X.abacus a).roll B).pre X.seeds

variable {X} {x y : X.Dot}

namespace Dot

variable (x : X.Dot)

abbrev left := B.grove.sheet (X.seeds.obj x.i)
abbrev right := X.ruler.sheet x.t
abbrev plate (a : Stamp M) := (X.abacus a).plate B (X.seeds.obj x.i) x.t
abbrev body := x.left * x.right
def Live := B.edict.head.Live x.body.tag

theorem live_iff (a : Stamp M) :
    (X.roll a).live x.i x.t ↔ x.Live := Abacus.live_iff ..

end Dot

def Edge.map (e : X.Edge x y) (a : Stamp M) :
    MX M (x.plate a).box (y.plate a).box :=
  match e with
  | .nav i f => (X.abacus a).nav B _ f
  | .stroke e t => (X.abacus a).stroke B (X.seeds.map e) t

variable [Serre.Available.{0}] {v : Viewer M}

end Punch

abbrev Playbill.Film (B : Playbill M D ι) [Serre.Available.{0}] (v : Viewer M) :=
  Filmback B.edict.st v (Valuable B.edict.st B.edict.head) B.reader

namespace Punch

variable {B : Playbill M D ι} {G : Graph} (X : Punch B G T)

def Good (a : Stamp M) :=
  ∀ {x : X.Dot}, x.Live → Valuable B.edict.st B.edict.head (x.plate a)

variable [Serre.Available.{0}] {v : Viewer M}
  (k : B.Film v) {a b : Stamp M}

def Admits (ha : X.Good a) :=
  ∀ {x y} (e : X.Edge x y) (hx : x.Live) (hy : y.Live),
    k.Reads (ha hx) (ha hy) (e.map a)

structure Wire (R : AirRelay B.edict.st v.lamp) (ha : X.Good a) (hb : X.Good b) where
  iso {x : X.Dot} : x.Live → Filmback.Across v R (x.plate a).box (x.plate b).box
  cuts {x} (h : Dot.Live x) : k.Exposes (ha h) (hb h) (iso h)
  natural {x y} (e : X.Edge x y) (hx : x.Live) (hy : y.Live) :
    R.af.map (v.airMap _ (e.map a)) ≫ₐ (iso hy).hom =
      (iso hx).hom ≫ₐ v.airMap _ (e.map b)

namespace Wire

variable {X k} {R : AirRelay B.edict.st v.lamp} {ha : X.Good a} {hb : X.Good b}
  (w : X.Wire k R ha hb) (aok : X.Admits k ha)
include w aok in
theorem admits : X.Admits k hb :=
  fun e hx hy => (w.cuts hx).reads (w.cuts hy) (aok e hx hy) (w.natural e hx hy)

omit [Serre.Available] in
theorem l {i t} (h : (X.roll b).live i t) : Dot.Live (X := X) ⟨i,t⟩ :=
  (Dot.live_iff ..).mp h

variable {F : AF B.reader.heart.C B.reader.heart.C} (i : AI (F.seq k.af) (k.af.seq R.af))

include w aok in
theorem natural_r {x y} (e : X.Edge x y) (h : x.Live) (g : y.Live) :
    F.map (B.reader.map _ _ (e.map a)) ≫ₐ ((w.cuts g).iso i).hom =
    ((w.cuts h).iso i).hom ≫ₐ B.reader.map _ _ (e.map b) :=
  (w.cuts h).natural i (w.cuts g) (aok e h g) (w.natural e h g)

def fits :
    ((X.roll a).post F.inRoll).Match (X.roll b) where
  live {j t} h := (Dot.live_iff (X := X) ⟨j,t⟩ a).mpr (l h)
  iso _ _ h :=
    let j := (w.cuts (l h)).iso i
    ⟨j.hom,j.inv,j.hom_inv,j.inv_hom⟩
  test x _ _ f h g := w.natural_r aok i (.nav x f) (l h) (l g)
  edge e t h g := w.natural_r aok i (.stroke e t) (l h) (l g)



include w aok in
theorem scaled {r} (s : R.Scales r) :
    ∃ F : AF B.reader.heart.C B.reader.heart.C,
      F.Scales r ∧ Nonempty (((X.roll a).post F.inRoll).Match (X.roll b)) :=
  let ⟨F,p,⟨i⟩⟩ := k.scale R s
  ⟨F,p,⟨w.fits aok i⟩⟩

variable (v) in
abbrev still := Relay.id B.edict.st.U (fun i => (v.lamp i).film)

variable (w : X.Wire k (still (B := B) v) ha hb)

def shift : (X.roll a).Match (X.roll b) :=
  w.fits aok k.identity

theorem square {x : X.Dot} (hx : x.Live) :
    (k.sq (ha hx)).Square (k.sq (hb hx)) (w.iso hx).hom
      (k.af.map ((w.shift aok).iso x.i x.t ((x.live_iff b).mpr hx)).hom) :=
  (w.cuts hx).square_id

end Wire

omit [Serre.Available] in
theorem good (s : B.Setup) (pad : 0 ≤ B.edict.st.pad)
    (head : B.edict.head.Valid B.edict.st.F)
    (rul : X.ruler.Accepts B.edict) {r} (p : X.placed a r) :
    X.Good a :=
  fun {x} hx => Abacus.Placed.valuable s rul p pad head ((x.live_iff a).mpr hx)

end Punch
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

