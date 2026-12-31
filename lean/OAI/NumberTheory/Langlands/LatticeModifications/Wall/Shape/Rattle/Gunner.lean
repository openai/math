module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tiller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Fogbow
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Exchange certificate on the nominal charts

`Fogbow`: perturbed exchange admits coherent transport on Airlock charts (through common
levels). On an exact exchange, we can also stay with the nominal
presentation `Beacon.roll` of the exchange. Indeed joins are unchanged. So use the
**same** fogbow argument (also available across the two presentations).

`Beacon.gun` supplies the raw perturbed-arrow certificate. Its relation is pitch; in
particular it inherits compatibility under further truncation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {m : ℕ}
  {M : Model (Layer.plain S m) A.T} {F : R.Alg}

lemma Exact.adjust (ex : r.Exact A.N) (t : R.Coord F) (e : S.inputs F) :
    r.Heats (A.T.input.app t) (A.T.adjust A.N t e) := by
  rw [← A.T.nudge_margin (m := 0)]
  exact ex.heats _ _ _

def spun (r : S.Rattle) : S.inputs ⟶ r.dst.inputs where
  app q := q ∘ r.perm.symm
  naturality _ _ := rfl

lemma spun_matches (r : S.Rattle) (q : S.inputs F) : r.Matches q (r.spun.app q) :=
  fun i => (congrArg q (r.perm.symm_apply_apply i)).symm

lemma Matches.spun {q : S.inputs F} {q' : r.dst.inputs F} (h : r.Matches q q') :
    r.spun.app q = q' := by
  funext j
  obtain ⟨i,rfl⟩ := r.perm.surjective j
  exact ((spun_matches r q) i).symm.trans (h i)

lemma spun_allowed (r : S.Rattle) {q : S.inputs F} {t} (hq : Allowed t q) :
    Allowed t (r.spun.app q) := by
  intro E f z
  rw [←r.spun.naturality, hq f z]
  rfl

namespace Airlock

variable (c : r.Airlock A M)

/-- Nominal chart, freely adding error variables. -/
def stack : r.Brume A M where
  U := c.coax.U ×ₛ S.inputs
  site := prod.lift (prod.fst ≫ c.coax.src) prod.snd
  y := prod.fst ≫ c.inlet ≫ c.y

lemma stack_show {k : ℕ∞} (i : k ≤ m) (u : c.coax.U F) (e) :
    (c.stack.showAt k).app (u,e) = (r.dst.forget i).app (c.coax.y.app u) :=
  (c.stack.showAt_lower i _).symm

lemma stack_opened (room : Ballroom M) (h : c.coax.Reeds) (ex : r.Exact A.N) :
    c.stack.Opened := by
  have sq : IsPullback prod.fst c.stack.site c.coax.src prod.fst := by
    refine IsPullback.of_bot ?_ rfl (prod.isPullback ..)
    exact prod.isPullback ..
  exact {
    affine := (room.pipe.base sq.flip).isAffine h.affine
    blows := h.blows.base sq
    joins := fun u => (h.joins u.1).congr (ex.adjust _ u.2)
    spaced := fun u hr => (h.spaced u.1 hr).heats (ex.adjust _ u.2)
  }

lemma stack_full {o : r.Spark A} (h : c.Good o) (ex : r.Exact A.N) (w : c.stack.U F) :
    let x := c.x.app (c.inlet.app w.1)
    (S.forget le_top).app x = c.stack.x.app w ∧
    r.Joins (c.stack.q.app w) x (c.stack.y.app w) :=
  ⟨h.inlet_x w.1, (h.inlet_joins w.1).congr (ex.adjust _ w.2)⟩

end Airlock

namespace Coax

variable {n : ℕ}

def signal (c : r.Coax M) (i : (n : ℕ∞)+1 ≤ m)
    (q : S.inputs F) (u v : c.U F) (a : S.Actor m F) (b : r.dst.Actor n F) : Prop :=
  r.Pitch (r.spun.app q) (Actor.lower i a)
    ((r.dst.forget i).app (c.y.app u)) ((r.dst.forget i).app (c.y.app v)) b

variable {c : r.Coax M} {T' : Trait r.dst} {i : (n : ℕ∞)+1 ≤ m}
  (t : c.Tuned T' ((n : ℕ∞)+1) i) (s : M.FlexLift A.N)

lemma reach_signal {q : S.inputs F} {u v : c.U F} {a b}
    (h : s.Stirs q (c.src.app u) (c.src.app v) a) (hb : c.signal i q u v a b) :
    (t.arch le_rfl).Reaches (r.spun.app q) u v b := by
  have g := Pitch.haul hb
  rw [forget_forget,forget_forget] at g
  obtain ⟨_,hq,d⟩ := h.drives
  have hd := congrArg Prod.fst d
  exact ⟨g.fits,spun_allowed r hq, Prod.ext hd g.act⟩

lemma signal_map {q : S.inputs F} {u v a b} (h : c.signal i q u v a b)
    {E} (f : F ⟶ E) :
    c.signal i (S.inputs.map f q) (c.U.map f u) (c.U.map f v) (Actor.map f a) (Actor.map f b) := by
  unfold signal
  rw [r.spun.naturality, Actor.lower_map, c.y.naturality, c.y.naturality,
    (r.dst.forget i).naturality,(r.dst.forget i).naturality]
  exact Pitch.map h f

lemma signal_comp {q : S.inputs F} {u v w a b a' b'} (h : c.signal i q u v a b)
    (k : c.signal i q v w a' b') :
    c.signal i q u w (a'*a) (b'*b) := by unfold signal; rw [map_mul]; exact Pitch.comp h k

def gunWith
    (sol : ∀ {F} {q : S.inputs F} {u v a},
      s.Stirs q (c.src.app u) (c.src.app v) a → ∃ b, c.signal i q u v a b) :
    (t.arch le_rfl).Tiller r.spun s where
  rel := c.signal i
  unique h k ha := Pitch.unique h k (ha.lower _) (spun_matches _ _)
  natural f _ _ _ _ _ h := signal_map h f
  comp h k := signal_comp h k
  nominal e := by
    unfold signal
    erw [(t.correspond _).spun]
    exact t.pitch e
  run h := by obtain ⟨b,hb⟩ := sol h; exact ⟨b,hb,reach_signal t s h hb⟩

end Coax

variable [ChartedAPI R.k] [LandAPI S]

lemma Airlock.stack_sol {n : ℕ} (c : r.Airlock A M)
    (room : Ballroom M) (op : c.stack.Opened) {s : M.FlexLift A.N}
    (lag : (n : ℕ∞)+1+2 ≤ m) {q : S.inputs F} {u v a}
    (h : s.Stirs q (c.coax.src.app u) (c.coax.src.app v) a) :
    ∃ b, c.coax.signal (le_self_add.trans lag) q u v a b := by
  obtain ⟨e,ha,rfl,k⟩ := h
  have link : c.stack.Link c.stack s (u,e) (v,e) a := ⟨ha,Prod.ext k rfl⟩
  obtain ⟨b,hb⟩ := (link.transport room op op lag).exists
  refine ⟨b,?_⟩
  rw [c.stack_show (le_self_add.trans lag),c.stack_show (le_self_add.trans lag)] at hb
  exact hb

namespace Beacon

variable {o : r.Spark A} {n : ℕ} {B : Ordnance r.dst}

def gun (b : Beacon o) (ab : r.Match A B) (pos : 1 ≤ n) (lag : n+3 ≤ m)
    (ex : r.Exact A.N) (s : (b.M.spool (by omega : 1 ≤ m)).FlexLift A.N) :
    (b.roll ab pos lag).arch.Tiller r.spun s :=
  let i : (n : ℕ∞)+1+2 ≤ m := by exact_mod_cast lag
  let c := b.air (by omega : 1 ≤ m)
  Coax.gunWith (b.tuned ab _ i) s (c.stack_sol (b.room _)
    (c.stack_opened (b.room _) (b.reeds _) ex) i)

omit [LandAPI S] in
/-- Like veil, project a higher stack to a common lower source level:
still open (so link transport applies, across any two such charts, also
across these and veil). -/
lemma stack_slide (b : Beacon o) (h : 1 ≤ n) (i : n ≤ m) (ex : r.Exact A.N) :
    ((b.air (h.trans i)).stack.slide (b.M.stair h i)).Opened :=
  ((b.air _).stack_opened (b.room _) (b.reeds _) ex).slide _ (b.blows ..)
    (by exact_mod_cast i)
    (fun _ z => congrArg (fun f => Hom.app f z) (b.M.stair_square h i).w)

end Beacon

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
