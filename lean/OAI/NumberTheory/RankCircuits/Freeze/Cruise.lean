module

public import OAI.NumberTheory.RankCircuits.Dynamo.Sight
public import OAI.NumberTheory.RankCircuits.Freeze.Aboard
public import OAI.NumberTheory.RankCircuits.SPD.HChamber
public import OAI.NumberTheory.RankCircuits.Freeze.Boarding
public import OAI.NumberTheory.RankCircuits.Freeze.Money
public import OAI.NumberTheory.RankCircuits.Flags.UI
public import OAI.NumberTheory.RankCircuits.Leaf.Normal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square Tunnel Dynamo Crystal.Deck


set_option synthInstance.maxSize 4096

structure Cruise (z : Archive) where
  C : Course z
  h : Hist
  t : ℝˢ

abbrev Pano (z : Archive) := HPanel (Port z.E)
abbrev Pano3 (z : Archive) := HChamber (Port z.E)

namespace Cruise
variable {z : Archive} (R : Cruise z) {s : Slot}

abbrev k := R.h.retire

structure Valid (a : Bay) : Prop where
  ok : R.h.OK
  has : a.Has R.h R.C.duet
  time : |R.t| ≤ 2 * W^3
  ready : Ready z.E R.t R.C.gamma

def clocks (p : Pano z) : Clocks :=
  ipair (R.t + p.a) (R.t + p.b)


theorem clocks_a (p : Pano z) : ifst (R.clocks p) = R.t + p.a := by simp [clocks]
theorem clocks_b (p : Pano z) : isnd (R.clocks p) = R.t + p.b := by simp [clocks]

theorem Valid.center {R : Cruise z} {a} (h : R.Valid a) {p : Pano z} (n : NS p) :
    Center (R.clocks p) := by
  rw [Center,clocks_a,clocks_b]
  trop only [h.time,n.pan_a.bounded,n.pan_b.bounded]

/-- Acceptable sail. -/
def Accepts (p : Pano z) (v : Move) : Prop :=
  NS p ∧ Aboard R.k p.c v

def Sailed (x : Pano3 z) (v : Move) : Prop :=
  NS x ∧ Aboard R.k x.panel.c v

def tack (p : Pano z) : Move := ply R.k p.c

theorem accepts {p : Pano z} (n : NS p) : R.Accepts p (R.tack p) :=
  ⟨n,aboard_ply n.pan_c⟩

theorem sailed {x : Pano3 z} (n : NS x) : R.Sailed x (R.tack x.panel) :=
  ⟨n,aboard_ply n.ch_panel.pan_c⟩

def polar (z : Archive) : Pano z := std (⟨-1,1,1⟩ : Panel (Port z.E))

variable [PlaceAPI] [Rails] [z.Ukulele] [z.Printer]

def pair (p : Pano z) : z.Z.Pt :=
  z.harp.twin z.seed R.h R.C.duet (R.clocks p)

def bow (p : Pano z) : z.Z.Pt :=
  z.motion (R.tack p) (R.pair p)

def look (l : Low s) (x : Pano3 z) (v : Move) : (z.Pool s).Pt :=
  z.look l (std true) R.h R.C.duet (R.clocks x.panel) x.theta v

structure Geometry : Prop where
  /-- Chamber isometry, through any remote Low slot. -/
  looks {s : Slot} (l : Low s) {x v y w} :
    R.Sailed x v → R.Sailed y w →
    ((R.look l x v).d (R.look l y w)).val =ₐ[2] hdist x y
  /-- Midpoint through monetary precision. -/
  half {s : Slot} (l : Low s) {x v y w b u} :
    R.Sailed x v → R.Sailed y w → R.Sailed b u →
    x.chord y (1/2) = b →
    Close ((R.look l x v).seg (R.look l y w) (1/2)) (R.look l b u)
  /-- UI in Sharp at unsheared canonical sails. -/
  ui {p q} : NS p → NS q → (R.bow p).UI (R.bow q)
  /-- Anti in Sharp, just one raw pair (no sailing). -/
  anti (x : ℝ) :
    (R.pair 0).tail (R.pair (polar _)) (topS.ofReal x) =ₐ[2]
      topS.ofReal (Normal.tail (Real.sqrt 2) x)


omit [PlaceAPI] [Rails] in
theorem Valid.node {R : Cruise z} {a} (h : R.Valid a) {p : Pano z} (n : NS p) :
    z.Node (.all R.k) (R.pair p) :=
  (z.harp.fired_activate_all z.seed h.ok ((centered_both _ _).mpr (h.center n))).output

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
