module

public import OAI.NumberTheory.Langlands.Search.Tile.World
public import OAI.NumberTheory.Langlands.Search.Tile.Zoom

/-!
# A tube at a cell of a partial path

This represents an interval in the first lattice after some axes have been fixed.
It is opened by the raw box (rectangle and previous jet restrictions), which
need not be disjoint from the lower endpoint of the interval. Both the box and
its low part (inside that endpoint) still have even jet distribution.

A dot on the next axis gives a new raw box. Weaving many dots in order will
specify the next lower endpoint.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

structure Tube (g n : ℕ) (L : Type) where
  bot : L
  raw : L
  base : Lab g n 0

namespace Tube

variable {g n : ℕ} {a : Ax g} {L : Type} [CompleteLattice L]
variable (p : Tube g n L) (w : World g n L)

def root : Tube g n L := ⟨⊥, ⊤, (0,0)⟩

def low : L := p.raw ⊓ p.bot
def top : L := p.bot ⊔ p.raw

lemma le : p.bot ≤ p.top := le_sup_left

def Inside (o : Tube g n L) : Prop := o.bot ≤ p.bot ∧ p.top ≤ o.top

def Apart (o : Tube g n L) : Prop := p.top ≤ o.bot ∨ o.top ≤ p.bot

variable {p} {o p' o' : Tube g n L}

lemma Inside.refl (p : Tube g n L) : p.Inside p := ⟨le_rfl, le_rfl⟩

lemma Inside.trans (h : p.Inside o) (h' : o.Inside o') : p.Inside o' :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩


lemma Apart.mono (h : p.Apart o) (hl : p'.Inside p) (hr : o'.Inside o) :
    p'.Apart o' :=
  h.imp (fun he => hl.2.trans (he.trans hr.1)) (fun he => hr.2.trans (he.trans hl.1))

variable (p)

/-- Physical rectangle contribution at a label. -/
def piece (l : Lab g n a) (r : Shape) : L :=
  Fin.cases (motive := fun a => Lab g n a → L)
    (fun j => w.G.rect j r.left r.right r.height)
    (fun i j => p.raw ⊓ w.G.jet p.base i j r.height)
    a l

variable (z : Zoom g n a)

/-- One-column rectangle up to the given height. -/
def strip (l : Lab g n a) (x : Col g n a) (y : ℕ) : L :=
  p.piece w l (z.shape (Stamp.stripe x y))

def prev (q : Dot g n a) : L := p.strip w z q.1 q.2.1 q.2.2.val

def tip (q : Dot g n a) : L := p.strip w z q.1 q.2.1 (q.2.2.val + 1)

/-- Child tube with prescribed lower endpoint. -/
def focus (q : Dot g n a) (bot : L) : Tube g n L :=
  ⟨bot,
    Fin.cases (motive := fun a => Zoom g n a → Dot g n a → L)
      (fun ζ v => p.tip w ζ v)
      (fun i ζ v => p.raw ⊓ w.slice p.base i v.1 (ζ.y v.2.2) (ζ.y (v.2.2.val + 1)))
      a z q,
    Fin.cases (motive := fun a => Lab g n a → Lab g n 0)
      id (fun _ _ => p.base) a q.1⟩

variable [Ranked L]

def width : ℝ := rk p.top - rk p.bot


lemma width_nonneg : 0 ≤ p.width := sub_nonneg.mpr (rk_mono p.le)

lemma width_eq : p.width = rk p.raw - rk p.low := by
  rw [width, top, sup_comm, ← gap_eq]
  rfl

structure OK (k : ℕ) : Prop where
  world : w.OK
  pos : 0 < p.width
  init : k = 0 → p = root
  raw : 0 < k → w.Even p.base k p.raw
  low : 0 < k → w.Even p.base k p.low

/-- Common specification for the transitions used in the path. -/
structure Step (q : Dot g n a) (child : Tube g n L) : Prop where
  ok : child.OK w (a.val + 1)
  inside : child.Inside p
  size : child.width = p.width * z.unit
  focus : child = p.focus w z q child.bot

lemma root_width [CutOK L] : (root : Tube g n L).width = den L := by
  simp [width, top, root, rk_bot]

lemma root_ok [CutOK L] (hw : w.OK) : root.OK w 0 :=
  ⟨hw, by rw [root_width]; exact hw.den_pos, fun _ => rfl,
    fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩

variable {p w z}
namespace OK

section
variable {i : Fin g} (hp : p.OK w i.succ)
include hp

lemma raw_even : w.Even p.base i.succ p.raw := hp.raw (Nat.succ_pos _)
lemma low_even : w.Even p.base i.succ p.low := hp.low (Nat.succ_pos _)


lemma slice_gap (j) {s t} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    gap (p.raw ⊓ w.slice p.base i j s t) p.bot = p.width * (t - s) := by
  rw [gap, inf_right_comm]
  change _ - rk (p.low ⊓ _) = _
  rw [hp.raw_even.slice_rank hp.world j hs ht he, hp.low_even.slice_rank hp.world j hs ht he,
    p.width_eq, sub_mul]

lemma jet_gap (j) {t} (ht : t ∈ Set.Icc 0 1) :
    gap (p.raw ⊓ w.G.jet p.base i j t) p.bot = p.width * t := by
  rw [← hp.world.jet_slice _ _ _ ht, hp.slice_gap _ World.zero_mem ht ht.1, sub_zero]

lemma opp_gap {s} (hs : s ∈ Set.Icc 0 1) :
    gap (p.raw ⊓ w.G.opp p.base i s) p.bot = p.width * (1 - s) := by
  rw [← hp.world.opp_slice _ _ (0,0) hs, hp.slice_gap _ hs World.one_mem hs.2]

end

variable (hp : p.OK w a)
include hp

lemma piece_le (l : Lab g n a) (r) : p.piece w l r ≤ p.raw := by
  cases a using Fin.cases
  · rw [hp.init rfl]
    exact le_top
  · exact inf_le_left

lemma focus_raw_le (q) (B) : (p.focus w z q B).raw ≤ p.raw := by
  cases a using Fin.cases
  · rw [hp.init rfl]
    exact le_top
  · exact inf_le_left


variable (hz : z.OK w.c)
include hz

lemma strip_mono (l x) {j k} (hk : k ≤ M g n) (h : j ≤ k) :
    p.strip w z l x j ≤ p.strip w z l x k := by
  cases a using Fin.cases
  · exact hp.world.valid.rect_mono l (hz.rect (Stamp.stripe_ok x (h.trans hk)))
      (hz.rect (Stamp.stripe_ok x hk)) le_rfl le_rfl (hz.y_mono.monotone h)
  · exact inf_le_inf le_rfl (hp.world.valid.jet_mono _ _ _
      (hz.y_mem (h.trans hk)) (hz.y_mem hk) (hz.y_mono.monotone h))

lemma prev_le_tip (q) : p.prev w z q ≤ p.tip w z q :=
  hp.strip_mono hz q.1 q.2.1 q.2.2.isLt (Nat.le_succ _)

lemma focus_forward {q B} (h : p.prev w z q ≤ B) :
    (p.focus w z q B).top = B ⊔ p.tip w z q := by
  cases a using Fin.cases
  · rfl
  · have he : p.tip w z q = p.prev w z q ⊔ (p.focus w z q B).raw :=
      hp.raw_even.jet_split hp.world q.1
        (hz.y_mem q.2.2.isLt.le) (hz.y_mem q.2.2.isLt)
        (hz.y_mono.monotone (Nat.le_succ _))
    rw [he, ← sup_assoc, sup_eq_left.mpr h]
    rfl


variable [CutOK L]

lemma piece_gap {s : Stamp g n a} (hs : s.OK) (l : Lab g n a) :
    gap (p.piece w l (z.shape s)) p.bot = p.width * (z.shape s).area := by
  cases a using Fin.cases
  · rw [hp.init rfl, root_width, gap]
    change rk (w.G.rect l (z.x s.left) (z.x s.right) (z.y s.height)) -
      rk (_ ⊓ (⊥ : L)) = _
    rw [inf_bot_eq, rk_bot, sub_zero, hp.world.rect_rank l (hz.rect hs)]
    rfl
  · rw [hz.area_eq hs]
    exact hp.jet_gap l (hz.y_mem hs.top)

lemma strip_gap (l x) {j} (hj : j ≤ M g n) :
    gap (p.strip w z l x j) p.bot = p.width * (z.unit * j) := by
  rw [strip, hp.piece_gap hz (Stamp.stripe_ok x hj), z.stripe_area]

lemma strip_zero (l x) : p.strip w z l x 0 ≤ p.bot := by
  rw [← gap_eq_zero, hp.strip_gap hz l x (Nat.zero_le _)]
  simp

lemma tip_gap (q) :
    gap (p.tip w z q) p.bot - gap (p.prev w z q) p.bot = p.width * z.unit := by
  rw [tip, prev, hp.strip_gap hz _ _ q.2.2.isLt, hp.strip_gap hz _ _ q.2.2.isLt.le,
    Nat.cast_succ]
  ring


/-- Saturating the dot width recovers the exact low part of the new tube.
Only the initial axis needs the assumption about the preceding column prefix;
later we can run backward. -/
lemma step {q B} (hlo : p.bot ≤ B) (hhi : B ≤ p.top)
    (hprev : a = 0 → p.prev w z q ≤ B)
    (he : (p.focus w z q B).width = p.width * z.unit) :
    p.Step w z q (p.focus w z q B) := by
  let f := p.focus w z q B
  suffices hw : w.Even f.base (a.val + 1) f.raw ∧
      ∃ Y, w.Even f.base (a.val + 1) Y ∧
        Y ≤ f.low ∧ rk f.raw - rk Y = p.width * z.unit by
    obtain ⟨hraw, Y, hY, hle, heq⟩ := hw
    have ey : Y = f.low := by
      rw [← he, width_eq] at heq
      exact eq_of_le_of_rk_ge hle (by unfold f at *; linarith only [heq])
    subst Y
    refine ⟨⟨hp.world, he.symm ▸ mul_pos hp.pos hz.unit_pos, ?_,
      fun _ => hraw, fun _ => hY⟩, ⟨hlo, ?_⟩, he, rfl⟩
    · exact fun e => (Nat.succ_ne_zero _ e).elim
    · exact sup_le hhi ((hp.focus_raw_le q B).trans le_sup_right)
  unfold f
  cases a using Fin.cases
  · refine ⟨hp.world.rect_even q.1 (hz.rect (Stamp.stripe_ok _ q.2.2.isLt)),
      p.prev w z q,
      hp.world.rect_even q.1 (hz.rect (Stamp.stripe_ok _ q.2.2.isLt.le)),
      le_inf (hp.prev_le_tip hz q) (hprev rfl), ?_⟩

    have hb : p.bot = ⊥ := by rw [hp.init rfl]; rfl
    have h := hp.tip_gap hz q
    rw [hb, gap, gap, inf_bot_eq, inf_bot_eq, sub_sub_sub_cancel_right] at h
    exact h
  · rename_i i
    have hs := hz.y_mem q.2.2.isLt.le
    have ht := hz.y_mem q.2.2.isLt
    have hst := hz.y_mono.monotone (Nat.le_succ q.2.2.val)
    refine ⟨hp.raw_even.restrict hp.world q.1 hs ht hst, _,
      hp.low_even.restrict hp.world q.1 hs ht hst,
      le_inf (inf_le_inf inf_le_left le_rfl)
        (inf_le_of_left_le (inf_le_of_right_le hlo)), ?_⟩
    have h := hp.slice_gap q.1 hs ht hst
    rw [gap, inf_right_comm] at h
    refine h.trans ?_
    rw [hz.unit_eq, Zoom.y, Zoom.y, Nat.cast_succ]
    ring

end OK
end Tube
end OAI.NumberTheory.Langlands.Search.Tile
