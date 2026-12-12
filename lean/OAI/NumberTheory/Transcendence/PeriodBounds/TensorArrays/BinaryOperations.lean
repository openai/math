module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralRules
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Binary stamp conveniences

Like `OAI.NumberTheory.Transcendence.Schanuel.GHZ.Bin` but ask only for the joint
injection data, as elsewhere in TensorArrays. Bridges Cloud.probe notation
for switches to literal presentation algebra. Thus our switches,
including those implemented with just a single-site separator,
are genuinely joins in every furnace at any bulk (cf.
OAI.NumberTheory.Transcendence.Schanuel.GHZ.Close.Switch `console_sup` in the
archimedean, register-bulk case).

Based also on Bin (structure fields adapted) and Mold's stamp
calculus. See sources there for further credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix

namespace TensorArrays

structure PairTag (l r : PortLayout) where
  portLayout : PortLayout
  inL : l.port → portLayout.port
  inR : r.port → portLayout.port
  locL : l.net.Local portLayout.net inL
  locR : r.net.Local portLayout.net inR
  injL : Function.Injective inL
  injR : Function.Injective inR
  ne (i j) : inL i ≠ inR j

namespace PairTag

@[implicit_reducible]
def ofStamp {m : Bool → PortLayout} (s : Stamp m) : PairTag (m false) (m true) :=
  ⟨s.portLayout, _, _, s.loc false, s.loc true, s.injective false, s.injective true,
    fun _ _ e => Bool.false_ne_true (s.sector e)⟩

abbrev both (l r : PortLayout) (b : Bool) := bif b then r else l

abbrev book (l r : PortLayout) : PairTag l r :=
  ofStamp (Stamp.book (both l r))

@[implicit_reducible]
def stamp (m : Bool → PortLayout) (s : PairTag (m false) (m true)) : Stamp m where
  portLayout := s.portLayout
  ink := Bool.rec s.inL s.inR
  loc := by rintro (_|_); exact s.locL; exact s.locR
  inj := by
    rintro ⟨_|_, i⟩ ⟨_|_, j⟩ e
    · rw [show i = j from s.injL e]
    · exact (s.ne _ _ e).elim
    · exact (s.ne _ _ e.symm).elim
    · rw [show i = j from s.injR e]

abbrev nest {m : Bool → Type} {n : ∀ b, m b → PortLayout} (t : ∀ b, Stamp (n b))
    (s : PairTag (t false).portLayout (t true).portLayout) :
    Stamp (fun z : Sigma m => n z.1 z.2) :=
  Stamp.nest t (stamp _ s)

abbrev inkSum {X Y : Type} (p : Tablet X) (q : Tablet Y)
    (a : p.clay.Ink) (b : q.clay.Ink) (s : PairTag a.portLayout b.portLayout) :
    (p.sum q).clay.Ink :=
  nest (p.sidesInk q a b) s

end PairTag

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : Gen X) (h : Gen Y)

abbrev meld (M : Matrix Y X ℂ) : Tablet Y :=
  (Tablet.single g).merge (Tablet.single h) M

abbrev meldInk (M) (s : PairTag g.portLayout h.portLayout) : (meld g h M).clay.Ink :=
  PairTag.inkSum (Tablet.single g) (Tablet.single h) (Clay.solo g) (Clay.solo h) s

lemma meld_bare_mat (M) (s : PairTag g.portLayout h.portLayout) :
    ((meld g h M).bare (meldInk g h M s)).mat =
      (M * g.mat) * probe s.inL + h.mat * probe s.inR := by
  classical
  apply ext_of_mulVec_single
  intro z
  rw [add_mulVec]
  simp only [← mulVec_mulVec, probe_mulVec]
  let p := meld g h M
  let a : p.clay.Ink := meldInk g h M s
  suffices aux : ∀ w : s.portLayout.port → ℂ,
      p.Sol ((a.stack p.clay.g).mat *ᵥ w)
        (M *ᵥ (g.mat *ᵥ (w ∘ s.inL)) + h.mat *ᵥ (w ∘ s.inR)) by
    exact (mulVec_mulVec ..).symm.trans ((p.sol_iff ..).mp (aux _)).2
  intro w
  dsimp only [p, meld]
  rw [Tablet.sol_merge]
  refine ⟨_,_,(Tablet.sol_single ..).mpr ?_,(Tablet.sol_single ..).mpr ?_, rfl⟩
  · exact funext fun x => a.stack_eval p.clay.g w ⟨false,()⟩ x
  · exact funext fun y => a.stack_eval p.clay.g w ⟨true,()⟩ y

lemma no_eqns (M) : IsEmpty (meld g h M).K := by
  constructor
  rintro ⟨_|_, i⟩ <;> exact Empty.elim i

end TensorArrays

namespace TensorArrays

variable {X Y : Type} [Fintype X] [Fintype Y]

@[implicit_reducible]
def dial (g : Gen X) (h : Gen Y) (M : Matrix Y X ℂ) (s : PairTag g.portLayout h.portLayout) : Gen Y where
  portLayout := s.portLayout
  mat := (M * g.mat) * probe s.inL + h.mat * probe s.inR
  surj := by
    classical
    rw [← meld_bare_mat]
    exact Gen.surj _

lemma bare_meld [DecidableEq Y] (g : Gen X) (h : Gen Y)
    (M : Matrix Y X ℂ) (s : PairTag g.portLayout h.portLayout) :
    (meld g h M).bare (meldInk g h M s) = dial g h M s :=
  Clay.gen_eq (meld_bare_mat ..)

@[implicit_reducible]
def opening (g h : Gen X) (s : PairTag g.portLayout h.portLayout) : Gen X where
  portLayout := s.portLayout
  mat := g.mat * probe s.inL + h.mat * probe s.inR
  surj := by
    classical
    rw [← Matrix.one_mul g.mat]
    exact (dial g h 1 s).surj

lemma dial_one [DecidableEq X] (g h : Gen X) (s : PairTag g.portLayout h.portLayout) :
    dial g h 1 s = opening g h s :=
  Clay.gen_eq (by rw [Matrix.one_mul])

open scoped Classical in
lemma inMat_probe {k : Subfield ℂ} {A B : Type} (f : A → B) :
    InMat k (probe f) :=
  InMat.one.submatrix f id

end TensorArrays

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι} {X Y : Frame ι}

open TensorArrays

structure PairFits (m : ValuedScale ι) {a b : ι → PortLayout}
    (s : ∀ i, PairTag (a i) (b i)) : Prop where
  rad : Cap m.U (fun i => (s i).portLayout.rad / m.eps i)
  sites : Cap m.U (fun i => (s i).portLayout.sites.card)

namespace BoundedGenerator

abbrev md (g : BoundedGenerator m d X) (i) := (g.gen i).portLayout
abbrev Tags (g : BoundedGenerator m d X) (h : BoundedGenerator m d Y) := (i : ι) → PairTag (g.md i) (h.md i)

@[implicit_reducible]
def dial (g : BoundedGenerator m d X) (h : BoundedGenerator m d Y)
    (M : Mats Y X) (k : InMats m.K M) (s : g.Tags h) (a : PairFits m s) : BoundedGenerator m d Y where
  gen i := TensorArrays.dial _ _ (M i) (s i)
  dim := h.dim
  rad := a.rad
  sites := a.sites
  field i := (((k i).mul (g.field i)).mul (inMat_probe _)).add
    ((h.field i).mul (inMat_probe _))

@[implicit_reducible]
def opening (g h : BoundedGenerator m d X) (s : g.Tags h) (a : PairFits m s) : BoundedGenerator m d X where
  gen i := TensorArrays.opening _ _ (s i)
  dim := h.dim
  rad := a.rad
  sites := a.sites
  field i := ((g.field i).mul (inMat_probe _)).add ((h.field i).mul (inMat_probe _))

abbrev pairBook (g : BoundedGenerator m d X) (h : BoundedGenerator m d Y) : g.Tags h :=
  fun _ => PairTag.book _ _

lemma pairBook_fits (g : BoundedGenerator m d X) (h : BoundedGenerator m d Y) :
    PairFits m (g.pairBook h) := by
  have e i :
      (g.pairBook h i).portLayout = (((g.scroll.sum h.scroll).pp i).portLayout) :=
    congrArg (fun m : Bool → PortLayout => PortLayout.sigma m)
      (show PairTag.both (g.md i) (h.md i) = fun b =>
        ((g.scroll.pp i).sides (h.scroll.pp i) b).portLayout by funext b; cases b <;> rfl)
  constructor <;> simp_rw [e]
  · exact (g.scroll.sum h.scroll).rad
  · exact (g.scroll.sum h.scroll).sites

lemma dial_one (g h : BoundedGenerator m d X) (s : g.Tags h) (a : PairFits m s) :
    g.dial h 1 .one s a = g.opening h s a :=
  BoundedGenerator.ext fun _ => TensorArrays.dial_one ..

end BoundedGenerator

namespace TensorArrays.TabletCalculus

open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis

variable (law : TabletCalculus) [Hot] (C : PriceSystem ι)

lemma on_limit (law : TabletCalculus) (C : PriceSystem ι) (d : Bulk ι) (X : Frame ι) :
    Promise.Limit C d X := law.2.2.2.2 _ C d X

include law

/-- A generator's volume in the normalization. -/
lemma on_briq (g : BoundedGenerator C.mood d X) :
    vol (g.scroll.lat C) = trim C.U (fun i => (C.wheel i).total (g.gen i) / d i) := by
  let z := law.on_limit C d X
  rw [← z.single, (z.semantics _ (Tray.single g)).weight _ (FitsClay.solo g)]
  simp_rw [law.2.2.1.single]

variable (g : BoundedGenerator C.mood d X) (h : BoundedGenerator C.mood d Y) (M : Mats Y X) (k : InMats C.K M)
  (s : g.Tags h) (a : PairFits C.mood s)

lemma dial_merge :
    ((Tray.single g).merge (Tray.single h) M k).lat C = (g.dial h M k s a).scroll.lat C := by
  obtain ⟨f,e,he⟩ :=
    ((law.on_limit C d Y).semantics _ ((Tray.single g).merge (Tray.single h) M k)).bare
      (fun i => meldInk _ _ (M i) (s i)) ⟨a.rad,a.sites⟩ (fun i => no_eqns ..)
  rw [he, show f = g.dial h M k s a from BoundedGenerator.ext fun i => (e i).trans (bare_meld ..)]

lemma on_dial :
    (g.dial h M k s a).scroll.lat C = (g.scroll.lat C).merge (h.scroll.lat C) M := by
  rw [← law.dial_merge,
    ((law.on_limit C d X).operations _ (Tray.single g)).merge (Tray.single h) M k,
    (law.on_limit C d X).single, (law.on_limit C d Y).single]

lemma on_opening (g h : BoundedGenerator C.mood d X) (s : g.Tags h) (a : PairFits C.mood s) :
    (g.opening h s a).scroll.lat C = g.scroll.lat C ⊔ h.scroll.lat C := by
  let z := law.on_limit C d X
  rw [← BoundedGenerator.dial_one, ← law.dial_merge, ← z.single g, ← z.single h]
  exact (z.operations _ (Tray.single g)).join (Tray.single h)

end TensorArrays.TabletCalculus
end OAI.NumberTheory.Transcendence.PeriodBounds
