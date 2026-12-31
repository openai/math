module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Preset
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Band

/-!
# A criterion for constructing coherent phases

Start with *dials* (unary phase labels) on single wires. The inputs to
this criterion only concern **generic** operators, their allowedness
and approximations in rank. Later we pass to seeds, poses, chart readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Shape Classical

variable {k : Type} [Field k]

namespace Canvas

variable (C : Canvas k)

/-- Events on K. We use them to detect all stage band elements. -/
structure Events where
  reg : Cof → Set C.K → Prop
  mono {S T : Cof} {d} : reg T d → S.val ⊆ T.val → reg S d
  compl {S d} : reg S d → reg S dᶜ
  slide {S d} (g) : reg S d → reg S ((· * g) ⁻¹' d)
  basis {S} {u : C.GroupAt S} {W} : IsOpen W → u ∈ W →
    ∃ d, reg S (C.proj S ⁻¹' d) ∧ u ∈ interior d ∧ d ⊆ W

abbrev Dial := Set C.K → C.d.R

/-- Advancement: generic translation by central time, and placement. -/
def advance (u : C.Dial) (t : ℝ) (p : C.pool.Move) : C.Dial :=
  fun d => C.d.move p (C.profile (u d) t)

namespace Events

variable {C} (E : C.Events)

/-- Event tester on a deletion: projections, support constraint. -/
structure Tests (S : Cof) (u : C.Dial) : Prop where
  idem {d} : E.reg S d → u d * u d = u d
  compl {d} : E.reg S d → u dᶜ = 1 - u d
  meets (l : List (Set C.K)) : (∀ d ∈ l, E.reg S d) →
    (l.map u).prod ≠ 0 → ∃ g, ∀ d ∈ l, g ∈ d

structure Unary (S : Cof) (i : C.pool.I) (u : C.Dial) : Prop extends E.Tests S u where
  mem {d} : E.reg S d → u d ∈ C.d.onWord {i}
  commute {a b} : E.reg S a → E.reg S b → Commute (u a) (u b)
  hard {d} : E.reg S d → C.Hard S (u d)
  cov {d} : E.reg S d → ∀ g,
    C.D.sc.tr (1,g) (u d) = u ((· * g⁻¹) ⁻¹' d)

def cells (S : Cof) (u : C.Dial) : Set C.d.R := {x | ∃ d, E.reg S d ∧ u d = x}

structure Pair (S : Cof) (i j : C.pool.I) (u v w : C.Dial) : Prop extends E.Tests S w where
  mem {d} : E.reg S d → w d ∈ C.d.onWord {i,j}
  scalar {d} : E.reg S d → C.X.OK S.val (w d)
  ratio {a b d} : E.reg S a → E.reg S b → E.reg S d →
    u a * v b * w d ≠ 0 → ∃ g ∈ a, ∃ h ∈ b, g * h⁻¹ ∈ d
  forward {d} : E.reg S d → C.Builds (E.cells S u ∪ E.cells S v) (w d)
  backward {a} : E.reg S a → C.Builds (E.cells S w ∪ E.cells S v) (u a)

end Events

/-- Input criterion: a supply of unary dials for which every two on disjoint
wires have scalar relative phase projectors. -/
structure Lab extends C.Events where
  Stock : C.pool.I → C.Dial → Prop
  some : ∃ i u, Stock i u
  advance {i u} : Stock i u → ∀ t (p : C.pool.Move), Stock (p i) (C.advance u t p)
  unary {i u} : Stock i u → ∀ S, toEvents.Unary S i u
  pair {i u j v} : Stock i u → Stock j v → i ≠ j → ∀ S, ∃ w, toEvents.Pair S i j u v w

namespace Lab

variable {C} (L : C.Lab) {S T : Cof}

/-- A carrier on stage S detecting events retained at stage T (usually S ⊆ T).
This requires detection in every pose representative. -/
structure Flag (S T : Cof) where
  i : C.pool.I
  u : C.Dial
  stock : L.Stock i u
  solid : C.Solid
  detects {d} : L.reg T d → ∀ (a : Kept C.E S.val) (r : a.val.Rep),
    solid.room.Detects i a.val
      (fun j => ((C.X.stage _).color i).seed j a)
      (solid.room.face a.val r (u d))

variable {L}

/-- Relax event requirements. -/
def Flag.weaken {R} (a : L.Flag S T) (f : T.val ⊆ R.val) : L.Flag S R where
  i := a.i
  u := a.u
  stock := a.stock
  solid := a.solid
  detects m := a.detects (L.mono m f)

end Lab

abbrev surface (S : Cof) := C.X.stage S.val
abbrev glass (S : Cof) := C.X.read S.val

/-- A chart operator supported on a word. -/
def Writes (S : Cof) (m : Finset C.pool.I) (x : C.d.R) : Prop :=
  ∃ y ∈ (C.surface S).word m, C.glass S y = x

theorem writes {S : Cof} {m x f} (t : C.X.Tracks S.val m x f)
    (acc : ∀ a, (C.surface S).Accept m a (f a)) :
    C.Writes S m x := by
  have o : (C.surface S).Obs m f := ⟨t.bg, acc⟩
  exact ⟨⟨f,m,o⟩,o,t.origin⟩

namespace Lab

variable {C} (L : C.Lab) {S : Cof}

theorem write_ratio (h : C.Solid) {T} (sub : S.val ⊆ T.val) (a b : L.Flag S T) {w}
    (r : L.toEvents.Pair T a.i b.i a.u b.u w) {d} (e : L.reg T d) :
    C.Writes S {a.i,b.i} (w d) := by
  obtain ⟨f, t⟩ := h.toGood.tracks ((r.scalar e).mono sub) (r.mem e)
  refine C.writes t ?_
  intro g _ y test
  let s : g.val.Rep := Classical.ofNonempty
  apply h.room.enlarge.reflect
  rw [← h.room.tracks g s t]
  rw [← (h.room.model g.val).move_one (h.room.face ..)]
  refine h.room.centralize g s (h.hard ((r.scalar e).mono sub)) _ (r.forward e) ?_
  rintro _ (⟨_,m,rfl⟩ | ⟨_,m,rfl⟩)
  · refine ⟨((L.unary a.stock T).hard m).mono sub, ?_⟩
    exact a.detects m g s 1 _ _ test.supp (test.seed a.i (by simp))
  · refine ⟨((L.unary b.stock T).hard m).mono sub, ?_⟩
    exact b.detects m g s 1 _ _ test.supp (test.seed b.i (by simp))

end Lab

variable {z y : Shape}

/-- Position move. -/
abbrev rm (f : C.Arrow z y) (p : C.Plan f) := (C.sub f).wireMove p

abbrev rotate (f : C.Arrow z y) (p) (u) :=
  C.advance u f.base.tag.toAdd (C.rm f p)

namespace Lab.Flag
variable {C} {L : C.Lab} {R S T : Cof}

/-- Place a flag. -/
def pull (h : C.Solid) (a : L.Flag S T) (inc : S.val ⊆ T.val)
    (f : C.Arrow (right R) (right S)) (p : C.Plan f) : L.Flag R T where
  i := C.rm f p a.i
  u := C.rotate f p a.u
  stock := L.advance a.stock _ _
  solid := h
  detects {d} m b t := by
    have v : C.Hard R (a.u d) :=
      (((L.unary a.stock T).hard m).mono inc).mono f.base.base.ok
    have c : ((C.X.stage R.val).color (C.rm f p a.i)) =
        (C.sub f).pull ((C.X.stage S.val).color a.i) := p.label _
    erw [rotate,Canvas.advance,h.room.move b t _ (v.tr _),h.room.turn b t _ v,c]
    exact (a.detects m ((C.sub f).index b) (t.shift f.base.tag.toAdd)).move (C.rm f p)

theorem mixed (a : L.Flag S T) (inc : S.val ⊆ T.val)
    (f : C.Arrow (mid R) (right S)) (p : C.Plan f)
    {d} (m : L.reg T d) :
    ∃ x ∈ (C.stage (mid R)).word {C.rm f p a.i}, C.read (mid R) x = C.rotate f p a.u d := by
  let y := C.rotate f p a.u d
  let z := C.rm f p a.i
  have adv := L.unary (L.advance a.stock f.base.tag.toAdd (C.rm f p)) T
  have hy : C.Hard R y := ((adv.hard m).mono inc).mono f.base.base.ok
  suffices r : (C.D.stage R.val).Obs {z} (fun g => C.D.sc.tr g y) from
    ⟨⟨_,_,r⟩,r,C.D.sc.tr_one hy.rat⟩
  have soft : C.D.OK R.val y := ⟨hy.rat,hy.retained,False.elim⟩
  refine ⟨C.D.family_bg _ soft (adv.mem m), ?_⟩
  intro g v j test
  let d' := (· * g.2⁻¹) ⁻¹' d
  let t := g.1.toAdd
  let s : ℝ := f.base.tag.toAdd
  have md : L.reg T d' := L.slide _ m
  have hx := ((L.unary a.stock T).hard md).rat
  have e : C.D.sc.tr g y = C.d.move (C.rm f p) (C.profile (a.u d') (t+s)) := by
    rw [show g = ((1,g.2) : C.G.Z) * time _ t by ext <;> simp [time,t]]
    have v : C.D.sc.tr (1,g.2) y = C.rotate f p a.u d' := adv.cov m _
    rw [C.D.sc.tr_mul _ _ hy.rat,v,C.profile_add hx]
    exact (C.D.sc.pres_move _).tr _ (C.D.sc.rat_tr _ hx)
  have c : (C.D.stage R.val).color z =
      (C.sub f).pull ((C.X.stage S.val).color a.i) := p.label _
  have q := test.seed z (by simp)
  rw [c] at q
  rw [e, ← a.solid.room.face_gen]
  exact a.detects md ((C.sub f).index g) () (C.rm f p) v j test.supp q

end Lab.Flag
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
