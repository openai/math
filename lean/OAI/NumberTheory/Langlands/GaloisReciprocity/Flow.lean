module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear.GearBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Finite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearCases
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Recital
public import OAI.NumberTheory.Langlands.WeavePP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Gear transports a recital
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith Filter
open scoped Ac

def homOfTerm {C : Ac} {S T : RawPP C} (f : ∀ {a}, S.pred a → T.pred a)
    (h : ∀ {a} (e : PPTerm S.pred a),
      f (e.eval (S := S) (fun x => x)) = e.eval (S := T) f) : S.Hom T where
  app := f
  app_top {a} := by simpa only [PPTerm.eval] using h (a := a) .top
  app_bot {a} := by simpa only [PPTerm.eval] using h (a := a) .bot
  app_sup x y := by simpa only [PPTerm.eval] using h (.sup (.var x) (.var y))
  app_inf x y := by simpa only [PPTerm.eval] using h (.inf (.var x) (.var y))
  app_map r x := by simpa only [PPTerm.eval] using h (.map r (.var x))
  app_pre r x := by simpa only [PPTerm.eval] using h (.pre r (.var x))

lemma sb_reduce_eq {R : Arith} (v : R.Place) {l h} (hle : h ≤ l) {X} (x y : Sb (v.reduce l h X)) :
    x = y := by
  have hz : (⊤ : Sb (v.reduce l h X)) ≤ ⊥ :=
    fun t _ => IsZeroA.iff_elements.mp (v.reduce_isZero hle X) t
  exact le_antisymm (le_top.trans (hz.trans bot_le)) (le_top.trans (hz.trans bot_le))

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ} {t : Terrain}

structure Flow (T : ETape P L) (U : ETape Q L) where
  gear : Gear P Q
  route : gear.loom.Route (fun _ => T) U
  good : gear.warp.Good
  spins : gear.loom.Spins

namespace Flow

variable {T : ETape P L} {U : ETape Q L} (f : Flow T U)

variable {A : R.Bundle} {B : S.Bundle}

def gcut (i : f.gear.loom.ticket (fun _ => A) B) : A.Cut → B.Cut :=
  f.gear.g.subVia (f.gear.cmp A B i)

def gpp (i : f.gear.loom.ticket (fun _ => A) B) : A.arrayPP.Hom B.arrayPP :=
  homOfTerm (fun {a} x => f.gcut (f.spins.array i a) x) <| fun {_} e =>
    f.good.toExact.term f.spins i (fun _ {_} x => x)
      (fun {a} x => f.gcut (f.spins.array i a) x) (fun _ => rfl) e

def wcut (i : f.gear.loom.ticket (fun _ => A) B) (p) (l h : ℝ) :=
  fun x : Sb (P.reduce p (f.gear.lens.time l) (f.gear.lens.time h) A.obj) =>
    f.gear.warp.win p l h i (fun _ => x)

def wpp (i : f.gear.loom.ticket (fun _ => A) B) (p) (l h : ℝ) :
    ((P.place p).arrayPP (f.gear.lens.time l) (f.gear.lens.time h) A).Hom
      ((Q.place p).arrayPP l h B) :=
  homOfTerm (fun {a} x => f.wcut (f.spins.array i a) p l h x) <| fun {a} e => by
    rcases le_total l h with hl|hl
    · exact f.good.toExact.win_term f.spins i p hl (fun _ {_} x => x)
        (fun {a} x => f.wcut (f.spins.array i a) p l h x) (fun _ => rfl) e
    · exact sb_reduce_eq (Q.place p) hl _ _

variable {D : Desk t} (s : Recital D T)

/-- Carry recital forward, reading the whole wheel. -/
def carry : Recital D U where
  generic B w := (f.gpp (f.route.slot B w)).comp (s.generic (f.gear.lens.frame B) _)
  localAt p B w l h := (f.wpp (f.route.slot B w) p l h).comp
    (s.localAt p (f.gear.lens.frame B) _ _ _)

lemma weaves {a} (x : D.F.pred a) :
    Weaves f.gear.warp (f.route.array f.spins a) (fun _ => s.glyph x) ((f.carry s).glyph x) :=
  fun _ _ => rfl

lemma ink (p) {a} (x : D.S.pred a) :
    (f.carry s).ink p x =
      dye f.gear.warp (f.route.array f.spins a) (fun _ => s.ink p x) := rfl

end Flow

variable {T : ETape P L} {U : ETape Q L} {D : Desk t}

/-- No loss of budgets. -/
def Recital.Widens (s : Recital D T) (r : Recital D U) : Prop :=
  ∀ {a} {x : D.F.pred a} {ε c}, (s.glyph x).Pays .full T.mult ε c →
    (r.glyph x).Pays .full U.mult ε c

lemma Recital.Widens.trans {S' : Arith} {Q' : PrimePlaces S'} {V : ETape Q' L}
    {s : Recital D T} {r : Recital D U} {q : Recital D V} (h : s.Widens r) (k : r.Widens q) :
    s.Widens q :=
  fun {_ _ _ _} h₀ => k (h h₀)

namespace Flow

variable (f : Flow T U) {s : Recital D T}

lemma widens (hT : T.Valid) : s.Widens (f.carry s) :=
  fun {_ x _ _} hx => Weaves.pays f.good (f.weaves s x) f.route.mult
    (.of_forall fun _ => ⟨hT.mult_pos.le, le_rfl⟩) (.of_forall fun _ => hx)

lemma laws (h : s.Laws) (hT : T.Valid) (hU : U.Valid) (hw : SameWeight f.gear.loom) :
    (f.carry s).Laws where
  rank x B w :=
    (f.good.rank (f.weaves s x B w)).unique
      (((route_mass f.route B).mul' (rk x)).congr' fun _ => (h.rank x _ _).symm)
  length p {a} x B w {l h'} hl := by
    apply mul_right_cancel₀ f.gear.lens.kpos.ne'
    rw [mul_assoc (rk x)]
    exact (hw.len f.good.toExact p hl (f.spins.array (f.route.slot B w) a)
      (fun _ => s.joint p x (f.gear.lens.frame B) _ _ _)).unique
      (((route_weight f.route B l h').mul' (rk x)).congr' fun _ =>
        (h.length p x _ _ (f.gear.lens.time_mono hl)).symm)
  turning p {a} x :=
    dye_pure f.good (f.route.array f.spins a)
      (.of_forall fun _ => h.turning p x)
  switch {p i u v x} hx := by
    rw [ink, ink]
    exact (f.weaves s x).splits f.good (.of_forall fun _ => h.switch hx)
  warm := {
    pure x := (f.weaves s x).pure f.good.toExact (.of_forall fun _ => h.warm.pure x)
    cheap x ε hε := by
      obtain ⟨c,hc⟩ := h.warm.cheap x ε hε
      exact ⟨c, f.widens (s := s) hT hc⟩
    for_ink p {_} x :=
      (f.weaves s (D.sf x)).ink f.good (k := fun _ => s.ink p x)
        (.of_forall fun _ => h.warm.for_ink p x)
    flat p {a} x :=
      dye_flat f.good.toExact (f.route.array f.spins a) (k := fun _ => s.ink p (D.hs x))
        (.of_forall fun _ => h.warm.flat p x)
    backed {a} x :=
      (f.weaves s (D.hf x)).backed f.good (fun _ hw => (hU.neutral hw).array a)
        (.of_forall fun _ => h.warm.backed x)
  }

def input (X : t.Frame L) (w : ℝ) := T.S (f.gear.lens.frame X) (f.gear.lens.width w)

def bridge (X : t.Frame L) (w : ℝ) (a) :
    IsoA (f.gear.c (((f.input X w).array a).obj)) (((U.S X w).array a).obj) :=
  f.spins.array (f.route.slot X w) a

lemma bridge_col (X : t.Frame L) (w : ℝ) {a} (r : Mor Mat.one a) :
    f.gear.c.map ((f.input X w).objArrayMat r) ≫ₐ (f.bridge X w a).hom =
      (f.bridge X w Mat.one).hom ≫ₐ (U.S X w).objArrayMat r := by
  rw [← f.spins.mat (f.route.slot X w)]
  exact f.gear.send (f.spins.array (f.route.slot X w) _)
    (f.spins.array (f.route.slot X w) a) (fun _ => (f.input X w).objArrayMat r)

variable (s)

lemma glyph {a} (x : D.F.pred a) (X w) :
    (f.carry s).glyph x X w =
      ((f.gear.bundle ((f.input X w).array a)).map ((U.S X w).array a)
        (f.bridge X w a).hom).push
          (f.gear.g.sub (s.glyph x (f.gear.lens.frame X) (f.gear.lens.width w))) := rfl

lemma joint (p) (x : (D.wheel p).Single) (X w l h) :
    (f.carry s).joint p x X w l h =
      (f.gear.reduced p l h (f.bridge X w Mat.one)).hom.push
        (f.gear.c.sub (s.joint p x (f.gear.lens.frame X) (f.gear.lens.width w)
          (f.gear.lens.time l) (f.gear.lens.time h))) := rfl

variable [IsDense R] {V : ETape P L} {G : Gear P P} (h : G.Rigid) (sl : G.Slides)
  (e : G.loom.Route (fun _ => T) V) (hT : T.Valid)

def ofRoute : Flow T V where
  gear := G
  route := e
  good := by
    have : ∀ p, (P.spec p).Good := fun _ => hT.places.spec trivial
    exact h.total.good sl.slide
  spins := Loom.spins_of_total h.total G.vary

omit [IsDense R] in
lemma valid (h : G.Rigid) (e : G.loom.Route (fun _ => T) V) (hT : T.Valid)
    (hp : 0 < G.mass) : V.Valid :=
  ⟨h.laws e hp hT.toLaws, hT.places⟩

omit [IsDense R] in
lemma laws_here (f : Flow T V) {s : Recital D T}
    (hs : s.Laws) (hT : T.Valid) (hV : V.Valid) : (f.carry s).Laws :=
  f.laws hs hT hV (fun _ => .of_forall fun _ => rfl)

end Flow

end OAI.NumberTheory.Langlands.GaloisReciprocity
