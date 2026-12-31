module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Scope.Enlarge.Widen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas

/-!
# Model faces at pose representatives

Without any pitch match on an operator, this evaluates it after
specifying a representative of a pose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Shape

variable {k : Type} [Field k]

namespace Canvas

variable (C : Canvas k)

/-- Hard test (bounded depth at deleted primes), still in the middle horizontal
wires. This accepts scalar standard operators and (later) unary phase projectors. -/
abbrev Hard (S : Cof) := Allowed C.D.sc C.D.circles S.val True

abbrev profile (x) (t) := C.D.sc.tr (time _ t) x

theorem profile_add {x} (h : C.D.sc.rat x) (t u) :
    C.profile x (t+u) = C.profile (C.profile x u) t := by
  unfold profile; rw [add_comm, time_add, C.D.sc.tr_mul _ _ h]

theorem profile_scalar {x} (h : C.X.sc.rat x) : C.profile x = C.X.profile x :=
  funext fun _ => C.includes.tr h _

/-- Wider lenses for the commutation argument; we will use these only as
auxiliary operator models, not as the stage itself. -/
structure Wide extends Scope C.E C.d where
  ruler (x) : rank x = C.D.sc.rank x
  enlarge : C.X.scope.Enlarge toScope
  closed : toScope.Closed
  bounded {S : Cof} {x} : C.Hard S x → ∀ p, toScope.Bounded (C.profile x) p
  strict {S : Cof} {x} : C.Hard S x → ∀ p ∈ S.val, ∀ e : C.E p, ∀ t,
    (window e).pole 0 (C.profile x t)

/-- Extra compatibility tests on a canvas. -/
structure Solid : Prop extends C.X.Good where
  hard {S x} : C.X.OK S.val x → C.Hard S x
  wide : Nonempty C.Wide

variable {C}

def Solid.room (h : C.Solid) : C.Wide := h.wide.some

namespace Wide

variable (h : C.Wide)

/-- Face value of a middle hard operator (junk if out of domain). -/
def face (a : Pose C.E) (i : a.Rep) (x : C.d.R) :=
  Classical.epsilon (h.Reads (C.profile x) a i)

theorem face_eq {a} {i} {x} {y} (e : h.Reads (C.profile x) a i y) :
    h.face a i x = y :=
  (Classical.epsilon_spec ⟨_,e⟩ : h.Reads _ _ _ _).unique e

theorem face_gen (x t) : h.face ⟨.gen,t⟩ () x = C.profile x t :=
  h.face_eq rfl

variable {S : Cof} (a : Kept C.E S.val) (i : a.val.Rep) {x y : C.d.R}

include h

theorem spec (hx : C.Hard S x) :
    h.Reads (C.profile x) a.val i (h.face a.val i x) := by
  obtain ⟨w,m⟩ := C.d.cover x
  apply Classical.epsilon_spec
  obtain ⟨⟨(_|l|l),t⟩,k⟩ := a
  · exact ⟨_,rfl⟩
  · exact ⟨_, ⟨(h.bounded hx _).safe t.2, w, fun _ => C.D.sc.tr_word _ hx.rat m⟩, rfl⟩
  · refine ⟨_, ⟨⟨0,le_rfl,.of_forall ?_⟩, w, fun _ => C.D.sc.tr_word _ hx.rat m⟩, rfl⟩
    intro n; rw [zero_mul]; exact h.strict hx _ k _ _

theorem tracks {w f} (t : C.X.Tracks S.val w x f) :
    h.face a.val i x = h.enlarge.map a.val (f a) := by
  apply h.face_eq
  rw [C.profile_scalar t.ok.rat]
  exact h.enlarge.read (t.reads a i)

theorem word {w} (hx : C.Hard S x) (m : x ∈ C.d.onWord w) :
    h.face a.val i x ∈ (h.model a.val).onWord w :=
  (h.spec a i hx).supp (fun _ => C.D.sc.tr_word _ hx.rat m)

theorem face_add (hx : C.Hard S x) (hy : C.Hard S y) :
    h.face a.val i (x+y) = h.face a.val i x + h.face a.val i y := by
  apply h.face_eq
  have e : C.profile (x+y) = _ := funext fun _ => C.D.sc.tr_add _ hx.rat hy.rat
  rw [e]; exact (h.spec a i hx).add (h.spec a i hy)

theorem face_mul (hx : C.Hard S x) (hy : C.Hard S y) :
    h.face a.val i (x*y) = h.face a.val i x * h.face a.val i y := by
  apply h.face_eq
  have e : C.profile (x*y) = _ := funext fun _ => C.D.sc.mul.tr _ hx.rat hy.rat
  rw [e]; exact (h.spec a i hx).mul (h.spec a i hy)

theorem face_scalar (c : k) : h.face a.val i (algebraMap k _ c) = algebraMap k _ c := by
  apply h.face_eq
  have e : C.profile (algebraMap k _ c) = _ :=
    funext fun _ => C.D.sc.tr_clear _ (C.D.sc.clear_algebraMap c)
  rw [e]; exact Scope.Reads.scalar _

theorem move (p) (hx : C.Hard S x) :
    h.face a.val i (C.d.move p x) = (h.model a.val).move p (h.face a.val i x) := by
  apply h.face_eq
  have e : C.profile (C.d.move p x) = _ :=
    funext fun _ => (C.D.sc.pres_move p).tr _ hx.rat
  rw [e]; exact (h.spec a i hx).move p

theorem turn (t) (hx : C.Hard S x) :
    h.face a.val i (C.profile x t) = h.face (a.val.shift t) (i.shift t) x := by
  apply h.face_eq
  rw [← funext fun u => C.profile_add hx.rat u t]
  exact (h.spec (a.shift t) (i.shift t) hx).shift

end Wide

variable (C)

/-- Closure for approximation in generic rank. -/
def Builds (gens : Set C.d.R) (x : C.d.R) :=
  ∀ r, 0 < r → ∃ y ∈ Algebra.adjoin k gens, C.D.sc.rank (x-y) ≤ r

theorem Wide.centralize {C : Canvas k} (h : C.Wide) {S : Cof} (a : Kept C.E S.val) (i : a.val.Rep)
    {x} (hx : C.Hard S x) {w : (h.model a.val).R}
    (p : C.pool.Move) {gens} (b : C.Builds gens x)
    (g : ∀ y ∈ gens, C.Hard S y ∧ Commute ((h.model a.val).move p (h.face a.val i y)) w) :
    Commute ((h.model a.val).move p (h.face a.val i x)) w := by
  refine ((h.spec a i hx).move p).commute_of_approx h.closed ?_
  intro r hr
  obtain ⟨y,m,l⟩ := b r hr
  obtain ⟨hy,e⟩ : C.Hard S y ∧ Commute ((h.model a.val).move p (h.face a.val i y)) w := by
    clear l
    induction m using Algebra.adjoin_induction with
    | mem => exact g _ ‹_›
    | algebraMap =>
      refine ⟨Allowed.of_clear (C.D.sc.clear_algebraMap _),?_⟩
      rw [h.face_scalar a, AlgHom.commutes]; exact Algebra.commutes ..
    | add _ _ _ _ hx hy =>
      refine ⟨hx.1.add hy.1,?_⟩
      rw [h.face_add a i hx.1 hy.1, map_add]; exact hx.2.add_left hy.2
    | mul _ _ _ _ hx hy =>
      refine ⟨Allowed.combo C.D.sc.mul hx.1 hy.1,?_⟩
      rw [h.face_mul a i hx.1 hy.1, map_mul]; exact hx.2.mul_left hy.2
  refine ⟨_,_,(h.spec a i hy).move p,e,fun t => ?_⟩
  dsimp only [profile]
  rw [h.ruler, ← map_sub, (C.D.sc.pres_move _).rank, mul_one, ← C.D.sc.tr_sub _ hx.rat hy.rat,
    C.D.sc.rank_tr _ (C.D.sc.rat_sub hx.rat hy.rat)]
  exact l

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
