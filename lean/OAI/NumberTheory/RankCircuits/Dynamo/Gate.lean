module
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec

inductive Mode | ignite | arc | mix
deriving DecidableEq, Inhabited

structure Gate where
  mode : Mode
  k : ℕ
  mid : ℕ
  /-- Conductance across j→j+1. -/
  edge : ℕ → ℝ
  /-- Absolute log-time offset from caller base clock
  (the latter possibly different for different axes). -/
  offset : ℕ → ℝ

namespace Gate

def shift (s : ℝ) (g : Gate) : Gate :=
  { g with offset := fun j => s + g.offset j }

def unary : Gate := ⟨.ignite, 2, 1, fun _ => 1, fun _ => 0⟩

/-- Mix: q on second input. -/
def mix (q : ℝ) : Gate :=
  ⟨.mix, 2, 1, fun j => if j = 0 then 1-q else q, fun _ => 0⟩


/-- B maximum length, w minimum edge, C maximum log clock offset. -/
structure OK (B : ℕ) (w C : ℝ) (g : Gate) : Prop where
  lo : 1 ≤ g.mid
  hi : g.mid < g.k
  cap : g.k ≤ B
  bounds : ∀ j, 1 ≤ j → j < g.k →
    w ≤ g.edge j ∧ g.edge j ≤ g.edge (j-1) ∧ g.edge (j-1) ≤ 1 ∧ |g.offset j| ≤ C
  leaf : g.mode = .ignite → g.k = 2

variable {B : ℕ} {w C C' : ℝ} {g : Gate}

theorem OK.first (h : g.OK B w C) :
    w ≤ g.edge 0 ∧ g.edge 0 ≤ 1 := by
  obtain ⟨a,b,c,_⟩ := h.bounds 1 le_rfl (h.lo.trans_lt h.hi)
  exact ⟨a.trans b, c⟩

theorem OK.last (h : g.OK B w C) :
    w ≤ g.edge (g.k-1) ∧ g.edge (g.k-1) ≤ 1 := by
  have := h.lo.trans_lt h.hi
  obtain ⟨a,b,c,_⟩ := h.bounds (g.k-1) (by omega) (by omega)
  exact ⟨a,b.trans c⟩

theorem OK.mono (h : g.OK B w C) (le : C ≤ C') : g.OK B w C' :=
  { h with
    bounds := fun j l r =>
      let ⟨a,b,c,d⟩ := h.bounds j l r
      ⟨a,b,c,d.trans le⟩ }


theorem OK.shift (h : g.OK B w C) {s} (le : |s| + C ≤ C') :
    (g.shift s).OK B w C' :=
  ⟨h.lo,h.hi,h.cap,fun j l r =>
    let ⟨a,b,c,d⟩ := h.bounds j l r
    ⟨a,b,c,(abs_add_le ..).trans ((add_le_add le_rfl d).trans le)⟩, h.leaf⟩

theorem unary_ok (b : 2 ≤ B) (hw : w ≤ 1) (hc : 0 ≤ C) :
    unary.OK B w C :=
  ⟨le_rfl, by decide, b, fun _ _ _ => ⟨hw,le_rfl,le_rfl,by simpa [unary]⟩, fun _ => rfl⟩

theorem mix_ok (b : 2 ≤ B) {q} (hw : 0 ≤ w) (l : w ≤ q) (r : q ≤ 1/2) (hc : 0 ≤ C) :
    (mix q).OK B w C := by
  refine ⟨le_rfl, by exact Nat.lt_succ_self _, b, ?_, fun _ => rfl⟩
  intro j lj rj
  change j < 2 at rj
  obtain rfl : j = 1 := by omega
  simp [mix]
  trop

end Gate

structure Term where
  live : List Bool → Prop
  gate : List Bool → Gate

namespace Term

def leaf : Term :=
  ⟨fun a => a = [], fun _ => Gate.unary⟩

def shift (s : ℝ) (e : Term) : Term :=
  ⟨e.live, fun a => (e.gate a).shift s⟩


def fork (g : Gate) (x y : Term) : Term where
  live
    | [] => True
    | false :: a => x.live a
    | true :: a => y.live a
  gate
    | [] => g
    | false :: a => x.gate a
    | true :: a => y.gate a

/-- Maximum depth D (leaf 0). -/
structure OK (B : ℕ) (w : ℝ) (D : ℕ) (C : ℝ) (e : Term) : Prop where
  root : e.live []
  child (a b) : e.live (a ++ [b]) ↔ e.live a ∧ (e.gate a).mode ≠ .ignite
  depth {a} : e.live a → a.length ≤ D
  gate {a} : e.live a → (e.gate a).OK B w C

variable {B D D' : ℕ} {w C C' : ℝ} {g : Gate} {e x y : Term}

theorem OK.mono (h : e.OK B w D C) (d : D ≤ D') (c : C ≤ C') : e.OK B w D' C' :=
  ⟨h.root,h.child,fun a => (h.depth a).trans d,fun a => (h.gate a).mono c⟩

theorem OK.shift (h : e.OK B w D C) {s} (c : |s| + C ≤ C') :
    (e.shift s).OK B w D C' :=
  ⟨h.root,h.child,h.depth,fun a => (h.gate a).shift c⟩

theorem leaf_ok (b : 2 ≤ B) (hw : w ≤ 1) (hc : 0 ≤ C) :
    leaf.OK B w D C := by
  refine ⟨rfl, ?_, ?_, fun _ => Gate.unary_ok b hw hc⟩
  · simp [leaf,Gate.unary]
  · rintro _ (rfl : _ = [])
    simp


theorem fork_ok (gok : g.OK B w C) (ng : g.mode ≠ .ignite)
    (hx : x.OK B w D C) (hy : y.OK B w D C) :
    (fork g x y).OK B w (D+1) C := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rintro (_|⟨_|_,a⟩) b
    · cases b
      · exact iff_of_true hx.root ⟨trivial,ng⟩
      · exact iff_of_true hy.root ⟨trivial,ng⟩
    · exact hx.child a b
    · exact hy.child a b
  · rintro (_|⟨_|_,a⟩) l
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (hx.depth (a:=a) l)
    · exact Nat.succ_le_succ (hy.depth (a:=a) l)
  · rintro (_|⟨_|_,a⟩) l
    · exact gok
    · exact hx.gate (a:=a) l
    · exact hy.gate (a:=a) l

end Term

end OAI.NumberTheory.RankCircuits.Dynamo.Spec
