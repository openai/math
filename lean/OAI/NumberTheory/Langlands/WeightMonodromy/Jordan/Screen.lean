module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Turnstile
import OAI.NumberTheory.Langlands.Panel.PanelRelabel

/-!
# Screening two-scale incidence

One roller at each level. Reduce panel on large alphabet also
to small alphabet. Four arenas, gradings and layouts from DD
become a track and coupled networks.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open _root_.Filter Topology Panel

/-! Restricting a panel through an equiprobable map onto
the small alphabet. -/

structure Window {Ω Ω' : Type} (f : Ω → Ω') where
  K : Type
  [fin : Finite K]
  [ne : Nonempty K]
  e : Ω ≃ Ω' × K
  fst (x) : f x = (e x).1

attribute [instance] Window.fin Window.ne

namespace Window
variable {Ω Ω' : Type} {f : Ω → Ω'} (w : Window f)

lemma exists_of_equip [Finite Ω] [Nonempty Ω] (hf : Equip f) : Nonempty (Window f) := by
  obtain ⟨K, e, he⟩ := hf
  have : Nonempty Ω' := ⟨f Classical.ofNonempty⟩
  have : Nonempty K := ⟨(e Classical.ofNonempty).2⟩
  have : Finite (Ω' × K) := Finite.of_equiv Ω e
  have : Finite K := Finite.of_surjective (Prod.snd (α := Ω')) Prod.snd_surjective
  exact ⟨⟨K, e, he⟩⟩

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]

@[implicit_reducible]
def panel (p : Panel Ω C D) : Panel Ω' C D := (p.relabel w.e).left

@[implicit_reducible]
def bundle (p : Bundle Ω) : Bundle Ω' where
  C := p.C
  D := p.D
  panel := w.panel p.panel
  X := p.X

variable [Finite Ω] [Finite Ω'] [Nonempty Ω] [Nonempty Ω']

lemma sparse [LengthComplete D] [BookAPI] {p : Panel Ω C D} (h : p.Sparse) :
    (w.panel p).Sparse :=
  (h.relabel _).left

omit [Nonempty Ω] [Nonempty Ω'] in
lemma slice (p : Panel Ω C D) (hf : Equip f) (X : C) (r : Reading Ω') (t) :
    (w.panel p).slice X r.point t = p.slice X (hf.pre r).point t := by
  have h : hf.pre r = (r.prod ⊥).comap w.e := by ext; simp [Equip.pre_same, w.fst]
  unfold panel
  rw [slice_left, slice_relabel, h, Reading.point_comap, Reading.point_prod,
    Reading.point_bot]

lemma eval [LengthComplete C] [LengthComplete D] [EvalAPI]
    {X : C} {I : Type} [Finite I]
    (p : Panel Ω C D) (hf : Equip f) (L : Layout X I) (r : I → Reading Ω') :
    p.eval L (fun i => (hf.pre (r i)).point) = (w.panel p).eval L (fun i => (r i).point) := by
  unfold Panel.eval
  apply congrArg ((p.J.relMap L.pack).carry ·)
  apply Score2.ext
  funext t
  rw [p.evalSpec.mix_ge, (w.panel p).evalSpec.mix_ge]
  simp only [w.slice p hf]
  rfl

end Window

/-! Lifting batches through a roller. -/

namespace Roller
variable {P : Pad} (R : Roller P) (X : R.SceneRoot) (a : Run)

abbrev High := ∀ j, Highs (R.ℓ j) (X.val j) (a j) (R.fee j)
abbrev End := ∀ j, Lates (R.ℓ j) (X.val j) (a j) (R.fee j)
abbrev All := ∀ j, Scene (R.ℓ j) (X.val j) (a j) (R.fee j)

def hi (e : R.High X a) (h) : R.Rig X (a.H h) where
  finite _ := inferInstance
  val j := (e j).high (h j)
  cost j := (e j).defect (h j)

def orbit (e : R.End X a) (h) (l : a.Late h) : R.Rig X (a.O h) where
  finite _ := inferInstance
  val j := (e j).orbit (h j) (l j)
  cost j := (e j).defect (h j) (l j)

def lo (e : R.All X a) (l) : R.Rig X (a.L l) where
  finite _ := inferInstance
  val j := (e j).low (l j)
  cost j := (e j).defect_low (l j)

def edge (e : R.All X a) (l h) : R.Rig X (a.Edges l h) where
  finite _ := inferInstance
  val j := (e j).edge (l j) (h j)
  cost j := (e j).defect_edge (l j) (h j)

variable [ScoreReady] [BookAPI] [EvalAPI] (fw : RollFraming)

def early (e : R.High X a) : Early (R.tube X) P a where
  toAtlas := R.atlas X
  framed := fw _ _
  high := R.hi X a e
  orbit h := (R.hi X a e h).map (a.orb h)
  group h := (R.hi X a e h).arrow_map (a.orb h)

def late (e : R.End X a) : Late (R.tube X) P a where
  toAtlas := R.atlas X
  framed := fw _ _
  orbit := R.orbit X a e

def start (e : R.All X a) : Start (R.tube X) P a where
  toEarly := R.early X a fw (fun j => (e j).toHighs)
  low := R.lo X a e
  edge := R.edge X a e
  left l h j := (e j).left (l j) (h j)
  right l h j := (e j).right (l j) (h j)

lemma early_matched (e : R.High X a) (he : ∀ j, (e j).Matched) :
    (R.early X a fw e).Matched :=
  fun h h' l l' f hf =>
    (R.hi X a e h).arrow_comp (a.orb h) (N := (R.hi X a e h').map (a.orb h')) (g := f)
      (fun j => he j (h j) (h' j) (l j) (l' j) (f j) (hf j))

lemma late_matched (e : R.End X a) (he : ∀ j, (e j).Matched) :
    (R.late X a fw e).Matched :=
  fun h h' l l' f hf j => he j (h j) (h' j) (l j) (l' j) (f j) (hf j)

variable [CopyAPI] (Y : R.SceneRoot) (m : R.motion X Y)

lemma early_maps (e : R.High X a) (e' : R.High Y a)
    (hm : ∀ j, (m j).OnHighs (e j) (e' j)) :
    (R.early X a fw e).Maps (R.beam m) (R.early Y a fw e') where
  root := R.copies_root _
  high h := (R.hi X a e h).copies (N := R.hi Y a e' h) (m := m) (fun j => hm j (h j))

lemma late_maps (e : R.End X a) (e' : R.End Y a)
    (hm : ∀ j, (m j).OnLates (e j) (e' j)) :
    (R.late X a fw e).Maps (R.beam m) (R.late Y a fw e') where
  root := R.copies_root _
  orbit h l := (R.orbit X a e h l).copies (N := R.orbit Y a e' h l) (m := m)
    (fun j => hm j (h j) (l j))

end Roller

lemma two_maps {T U V : Tube} {P : Pad} {a : Run}
    {X : Late T P a} {Y : Late U P a} {Z : Late V P a} {f : Beam T U} {g : Beam U V}
    (h : X.Maps f Y) (k : Y.Maps g Z) :
    X.Maps (g.comp f) Z where
  root _ hx := ((h.root hx).map g).trans (k.root hx)
  orbit i l _ hx := ((h.orbit i l hx).map g).trans (k.orbit i l hx)

/-! Placing both rollers on the same screen. Common
rate is assumed also after repetition correction. -/

variable {P Q : Pad} {a b : Run}

structure Screen (k : Cord a b) (r : Reduction Q P) where
  d : Dial
  data (j) : PanelData (Q.paper.Ω j) (d.n j) (k j)
  window (j) : Window (r.word j)
  rate (j) : (data j).panel.rate = Q.paper.rate j
  rate_eq : P.paper.rate = Q.paper.rate
  rate_small : P.rate = d.rate
  rate_big : Q.rate = d.rate
  growth_small : Growth P d.n
  growth_big : Growth Q (fun j => 2 ^ d.n j)

namespace Screen
variable {k : Cord a b} {r : Reduction Q P} (s : Screen k r)

abbrev dd (j) := (s.data j).dd

lemma dial_one (d : Dial) (j) : d.rate j ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (d.two j).trans' (by decide))

@[implicit_reducible]
def big : Roller Q where
  box j := (s.data j).toBundle
  sparse j := (s.data j).sparse
  rate := s.rate
  decay := s.rate_big.symm ▸ s.d.grows_real.inv_tendsto_atTop
  le_one := s.rate_big.symm ▸ dial_one s.d
  m j := 2 ^ s.d.n j
  two j := (s.d.two j).trans (Nat.lt_two_pow_self.le)
  grows := tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) s.d.grows
  growth := s.growth_big

variable [BookAPI]

@[implicit_reducible]
def small : Roller P where
  box j := (s.window j).bundle (s.data j).toBundle
  sparse j := (s.window j).sparse (s.data j).sparse
  rate j := (s.rate j).trans (congrFun s.rate_eq.symm j)
  decay := s.rate_small.symm ▸ s.d.grows_real.inv_tendsto_atTop
  le_one := s.rate_small.symm ▸ dial_one s.d
  m := s.d.n
  two := s.d.two
  grows := s.d.grows
  growth := s.growth_small

@[implicit_reducible]
def smallRoot (X : s.big.SceneRoot) : s.small.SceneRoot := ⟨X.val, X.size⟩

@[implicit_reducible]
def smallMove {X Y} (m : s.big.motion X Y) :
    s.small.motion (s.smallRoot X) (s.smallRoot Y) := m

lemma fee_le (j) : s.big.fee j ≤ s.small.fee j := by
  show tol (2 ^ s.d.n j) ≤ tol (s.d.n j)
  unfold tol
  exact inv_anti₀ (pow_pos (s.d.pos j) _)
    (pow_le_pow_left₀ (s.d.pos j).le (Nat.cast_le.mpr Nat.lt_two_pow_self.le) _)

/-- Large-scale layouts can also be used on the smaller roller. -/
def shrink {X I} (L : s.big.Rig X I) : s.small.Rig (s.smallRoot X) I where
  finite := L.finite
  val := L.val
  cost j := (L.cost j).trans (s.fee_le j)

variable [ScoreReady] [EvalAPI]

lemma sync {X I} (L : s.big.Rig X I) :
    r.Sync L.sheet (s.shrink L).sheet := by
  let := L.finite
  intro q
  have eq : L.sheet.ev (lit (r.pre q)) = (s.shrink L).sheet.ev (lit q) := by
    ext j
    exact (s.window j).eval (s.big.pan j) (r.equip j) (L.val j) (q j)
  rw [eq]

/-! Networks. -/

def X0 : s.big.SceneRoot :=
  ⟨fun j => (s.dd j).X0, fun j => (s.dd j).len0⟩

def X1 : s.big.SceneRoot :=
  ⟨fun j => (s.dd j).X1, fun j => (s.dd j).len1⟩

def X2 : s.big.SceneRoot :=
  ⟨fun j => (s.dd j).X2, fun j => (s.dd j).len2⟩

def X3 : s.big.SceneRoot :=
  ⟨fun j => (s.dd j).X3, fun j => (s.dd j).len3⟩

def g1 : s.big.motion s.X0 s.X1 := fun j => (s.dd j).g1

def g2 : s.big.motion s.X1 s.X2 := fun j => (s.dd j).g2

def g3 : s.big.motion s.X2 s.X3 := fun j => (s.dd j).g3

def gh : s.big.motion s.X3 s.X3 := fun j => (s.dd j).gh

def track : Track where
  T0 := s.big.tube s.X0
  T1 := s.big.tube s.X1
  T2 := s.big.tube s.X2
  T3 := s.big.tube s.X3
  g1 := s.big.beam s.g1
  g2 := s.big.beam s.g2
  g3 := s.big.beam s.g3
  gh := s.small.beam (s.smallMove s.gh)

variable [CopyAPI] (fw : RollFraming)

def b0 : s.big.All s.X0 b := fun j => (s.dd j).b0
def b1 : s.big.High s.X1 b := fun j => (s.dd j).b1
def b2 : s.big.High s.X2 b := fun j => (s.dd j).b2
def b3 : s.big.End s.X3 b := fun j => (s.dd j).b3

abbrev Y0 := s.smallRoot s.X0
abbrev Y1 := s.smallRoot s.X1
abbrev Y2 := s.smallRoot s.X2
abbrev Y3 := s.smallRoot s.X3

def s0 : s.small.All s.Y0 a := fun j => (s.dd j).s0
def s1 : s.small.High s.Y1 a := fun j => (s.dd j).s1
def s2 : s.small.End s.Y2 a := fun j => (s.dd j).s2
def s3 : s.small.End s.Y3 a := fun j => (s.dd j).s3

def largeNet : LargeNet s.track Q b where
  start := s.big.start _ b fw s.b0
  anchor := s.big.early _ b fw s.b1
  middle := s.big.early _ b fw s.b2
  dest := s.big.late _ b fw s.b3
  move := s.big.early_maps s.X0 b fw _ s.g1 (fun j => (s.b0 j).toHighs) s.b1
    (fun j => (s.dd j).copy_b1)
  second := s.big.early_maps _ b fw _ s.g2 s.b1 s.b2 (fun j => (s.dd j).copy_b2)
  critical := s.big.early_matched _ b fw s.b2 (fun j => (s.dd j).match_b2)
  third := s.big.late_maps s.X2 b fw _ s.g3 (fun j => (s.b2 j).lates) s.b3
    (fun j => (s.dd j).copy_b3)
  final := s.big.late_matched _ b fw s.b3 (fun j => (s.dd j).match_b3)

def smallNet : SmallNet s.track P a where
  start := s.small.start _ a fw s.s0
  anchor := s.small.early _ a fw s.s1
  dest := s.small.late _ a fw s.s3
  move := s.small.early_maps s.Y0 a fw _ (s.smallMove s.g1)
    (fun j => (s.s0 j).toHighs) s.s1 (fun j => (s.dd j).copy_s1)
  critical := s.small.early_matched _ a fw s.s1 (fun j => (s.dd j).match_s1)
  path := by
    have h := s.small.late_maps s.Y1 a fw _ (s.smallMove s.g2)
      (fun j => (s.s1 j).lates) s.s2 (fun j => (s.dd j).copy_s2)
    have k := s.small.late_maps _ a fw _ (s.smallMove s.g3) s.s2 s.s3
      (fun j => (s.dd j).copy_s3)
    exact two_maps h k
  final := s.small.late_matched _ a fw s.s3 (fun j => (s.dd j).match_s3)
  horiz := s.small.late_maps _ a fw _ (s.smallMove s.gh) s.s3 s.s3 (fun j => (s.dd j).copy_sh)

lemma coupled : Coupled k r (s.smallNet fw) (s.largeNet fw) where
  root := s.sync (s.big.root s.X1)
  low l l' f h := by
    let L := s.big.lo _ b s.b0 l
    have ar : (s.shrink L).Arrow (s.small.lo _ a s.s0 l') f :=
      fun j => (s.dd j).common_low (l j) (l' j) (f j) (h j)
    exact ⟨(s.shrink L).sheet, s.sync L, (s.shrink L).finer ar⟩
  late i i' l l' f h := by
    let L := s.big.orbit _ b s.b3 i l
    let D := s.shrink L
    have tr : (D.map f).Tracks (s.smallMove s.gh) (s.small.orbit _ a s.s3 i' l') :=
      fun j => (s.dd j).horizontal (i j) (i' j) (l j) (l' j) (f j) (h j)
    exact ⟨D, (D.map f).sheet, s.sync L, D.finer (D.arrow_map f), (D.map f).copies tr⟩

end Screen

public theorem realize_panel [ScoreReady] [BookAPI] [EvalAPI] [CopyAPI]
    (fw : RollFraming) : Realization PanelPermit := by
  intro d S t u a b k h ht hu r
  let : ∀ j, Fintype (u.paper.Ω j) := fun _ => Fintype.ofFinite _
  choose data rate using fun j => h j (u.paper.Ω j) _ (u.paper.rate_pos j)
  let s : Screen k r :=
    { d := d, data := data
      window := fun j => (Window.exists_of_equip (r.equip j)).some
      rate := rate, rate_eq := rfl
      rate_small := rfl, rate_big := rfl
      growth_small := ht, growth_big := hu }
  exact ⟨s.track, s.smallNet fw, s.largeNet fw, s.coupled fw⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
