/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Steps
public import OAI.NumberTheory.RankCircuits.Flags.Cone
public import OAI.NumberTheory.RankCircuits.NSA.Select

/-!
# Rounding

A Pick selects one t per cell. Round flags by sampling cuts there.
Given a legal step objective on the line, there is a Pick minimizing the
objective on each cell; then rounding can only decrease that cost.

-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

structure Pick (s : Grain G) where
  sample : s.cell → ℝˢ
  legal : Legal sample
  has (i) : s.Has i (sample i)

namespace Pick

variable {s : Grain G}

instance : Law s.Pick ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull sample

instance : AllLegal s.Pick := ⟨fun p => p.legal⟩

@[legal] theorem legal_mk : Legal (@Pick.mk G) := by
  legal_intro I s' hs f hf l hl h hh; exact hf

@[legal] theorem legal_sample : Legal (@sample G) := by
  legal_intro I s' hs f hf; exact hf

variable (p : s.Pick)

attribute [trop_trigger sample] has

open Classical in
def snap (t : ℝˢ) : ℝˢ :=
  if h : s.Inside t then p.sample (s.cellAt t h) else t

@[legal] theorem legal_snap : Legal (@snap G) := by unfold snap; legal

theorem snap_cell {t i} (h : s.Has i t) : p.snap t = p.sample i := by
  rw [snap,dite_eq_left h.inside,h.cellAt]

def Minimizes (f : ℝˢ → G.R) : Prop :=
  ∀ i t, s.Has i t → f (p.sample i) ≤ f t

theorem Minimizes.snap {p : s.Pick} {f} (m : p.Minimizes f) (t) :
    f (p.snap t) ≤ f t := by
  rw [Pick.snap]; split
  · exact m _ _ (has_cellAt _)
  · exact le_rfl

end Pick

def ends (s : Grain G) : s.Pick :=
  ⟨s.right,by legal,s.has_right⟩

@[legal] theorem legal_ends : Legal (@ends G) := by unfold ends; legal

instance {s : Grain G} : Inhabited s.Pick := ⟨s.ends⟩

universe u

/-- Legal selection of cell-wise minimizers. -/
theorem choose_pick {I : Obj.{u}} [Testable I] (s : I → Grain G) (f : I → ℝˢ → G.R)
    (u : I → Grain G) (sub : ∀ i, s i ⊆ u i)
    (hs : ∀ i t, (s i).Inside t → t ≤ (u i).hi → f i ((u i).ceil t) = f i t)
    (ls : Legal s := by legal) (lu : Legal u := by legal) (lf : Legal f := by legal) :
    ∃ p : ∀ i, (s i).Pick, Legal p ∧ ∀ i, (p i).Minimizes (f i) := by
  classical
  let P (i : I) (j : (s i).cell) (t : ℝˢ) :=
    (s i).Has j t ∧ ∀ a, (s i).Has j a → f i t ≤ f i a
  have ex : ∃ t : ∀ i, (s i).cell → ℝˢ, Legal t ∧ ∀ i j, P i j (t i j) := by
    refine select2 (by legal) P ?_
    intro K _ i li j lj
    let g (k : K) (a) :=
      if (s (i k)).Has (j k) a then a else (s (i k)).right (j k)
    obtain ⟨b,lb,r⟩ := Legal.choose_min
      (f := fun k a => f (i k) (g k ((u (i k)).weight a))) (by legal) (by legal)
    refine ⟨fun k => g k ((u (i k)).weight (b k)), by legal, fun k => ⟨?_,fun a h => ?_⟩⟩
    · dsimp only [g]; split
      · assumption
      · exact has_right ..
    · have m := sub _ ((s (i k)).right_mem (j k))
      have ah := h.2.trans (le_hi m)
      obtain ⟨w,e⟩ := exists_weight_eq (ceil_mem ah)
      have gw : g k ((u (i k)).weight w) = (u (i k)).ceil a := by
        rw [e]
        exact ite_eq_left ⟨h.1.trans_le (le_ceil ah),ceil_le m h.2⟩
      exact (r k w).trans_eq (by rw [gw,hs _ _ h.inside ah])
  obtain ⟨t,_,r⟩ := ex
  exact ⟨fun i => ⟨t i, by legal, fun j => (r i j).1⟩, by legal, fun i j => (r i j).2⟩

theorem exists_pick (s : Grain G) (f : ℝˢ → G.R)
    (u : Grain G) (sub : s ⊆ u)
    (hs : ∀ t, s.Inside t → t ≤ u.hi → f (u.ceil t) = f t)
    (lf : Legal f := by legal) :
    ∃ p : s.Pick, p.Minimizes f :=
  let ⟨p,_,m⟩ := choose_pick (fun _ : s.index => s) (fun _ => f)
    (fun _ => u) (fun _ => sub) (fun _ => hs)
  ⟨p Classical.ofNonempty,m _⟩

theorem exists_pick_cut {C : HX G κ} {V : C.Obj} (s : Grain G) (X : V.Flag) (f : V.Sub → G.R)
    (lf : Legal f := by legal) :
    ∃ p : s.Pick, p.Minimizes (fun t => f (X.cut t)) :=
  let ⟨r,h⟩ := X.grain
  exists_pick s _ (s ∪ r) subset_union_left
    (fun _ _ ht => congrArg f ((h.mono subset_union_right).ceil ht))

/-- Upper bound on the mesh. -/
def Fine (s : Grain G) (d : ℝˢ) : Prop :=
  0 ≤ d ∧ ∀ i, s.width i ≤ d

theorem Pick.snap_bounds {s : Grain G} (p : s.Pick) {d} (h : s.Fine d) (t) :
    t-d ≤ p.snap t ∧ p.snap t ≤ t+d := by
  rw [snap]; split
  · next e => trop [h.2 (s.cellAt t e),has_cellAt e]
  · trop [h.1]

end NSA.Grain

namespace HX.Obj.Flag
variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {s : Grain G} (X : V.Flag) (p : s.Pick)

/-- Round by selecting a level in each cell. Clips scores to [lo,hi]. -/
def round :=
  steps s (fun i => X.cut (p.sample i))
    (fun i j h => X.antitone ((p.has i).lt (p.has j) h).le)

@[legal] theorem legal_round : Legal (@round G κ C) := by unfold round; legal

theorem round_on : (X.round p).On s := steps_on ..

theorem round_cell {i t} (h : s.Has i t) :
    (X.round p).cut t = X.cut (p.sample i) := steps_cell _ _ h

@[simp] theorem round_cut_right (i) :
    (X.round p).cut (s.right i) = X.cut (p.sample i) :=
  X.round_cell p (s.has_right i)

variable {X} {Y : W.Flag}

theorem On.round (hx : X.On s) : X.round p = X :=
  (round_on ..).ext hx fun i =>
    (round_cut_right ..).trans (hx.cell (p.has i))

theorem Within.cut_round (hx : X.Within s.lo s.hi) (t) :
    (X.round p).cut t = X.cut (p.snap t) := by
  rw [Grain.Pick.snap]
  split
  · exact X.round_cell p (Grain.has_cellAt _)
  · next h =>
      rcases le_or_gt t s.lo with lo | lo
      · rw [(X.round_on p).low lo,hx.low lo]
      · have hi : s.hi < t := not_le.mp (mt (And.intro lo) h)
        rw [(X.round_on p).high hi,hx.high hi]

theorem Within.round_cross_le (hx : X.Within s.lo s.hi) (hy : Y.Within s.lo s.hi)
    (h : V.Sub → W.Sub → G.R) (m : p.Minimizes (fun t => h (X.cut t) (Y.cut t)))
    (l : Legal h := by legal) :
    (X.round p).cross (Y.round p) h ≤ X.cross Y h := by
  layer t
  rw [hx.cut_round,hy.cut_round]
  exact sub_le_sub (m.snap t) le_rfl

theorem Within.round_lift_le (hx : X.Within s.lo s.hi)
    (h : V.Sub → G.R) (m : p.Minimizes (fun t => h (X.cut t)))
    (l : Legal h := by legal) :
    (X.round p).lift h ≤ X.lift h :=
  hx.round_cross_le p hx (fun x _ => h x) m

theorem Within.round_bounds (hx : X.Within s.lo s.hi)
    {d} (h : s.Fine d) (md : G.Mod d := by score_mod) :
    X.shift (-d) md.neg ≤ X.round p ∧ X.round p ≤ X.shift d md := by
  constructor <;> intro t <;> rw [cut_shift,hx.cut_round] <;>
    exact X.antitone (by trop [p.snap_bounds h t])

theorem round_mono {X' : V.Flag} (h : X ≤ X') : X.round p ≤ X'.round p := by
  intro t
  rcases s.cases t with k | k | ⟨i,k⟩
  · rw [(X'.round_on p).low k]; exact le_top
  · rw [(X.round_on p).high k]; exact bot_le
  · rw [X.round_cell p k,X'.round_cell p k]; exact h _

theorem Within.round {a b} (hx : X.Within a b) (ha : a ∈ s) (hb : b ∈ s) :
    (X.round p).Within a b := by
  have ma := s.mod ha
  have mb := s.mod hb
  obtain ⟨l,r⟩ := (within_iff X a b ma mb).mp hx
  exact (within_iff _ _ _ ma mb).mpr
    ⟨by simpa [(on_const ha).round] using round_mono p l,
     by simpa [(on_const hb).round] using round_mono p r⟩

theorem round_inf (X X' : V.Flag) :
    (X ⊓ X').round p = X.round p ⊓ X'.round p :=
  (round_on ..).ext ((X.round_on p).inf (X'.round_on p)) fun i => by simp


theorem round_sup (X X' : V.Flag) :
    (X ⊔ X').round p = X.round p ⊔ X'.round p :=
  (round_on ..).ext ((X.round_on p).sup (X'.round_on p)) fun i => by simp

theorem _root_.OAI.NumberTheory.RankCircuits.HX.CutMap.map_round (f : CutMap V W) (X : V.Flag) (p : s.Pick) :
    f.map (X.round p) = (f.map X).round p :=
  ((X.round_on p).map f).ext (round_on ..) fun i => by simp

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
