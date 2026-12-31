module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Regear
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Yearly comparison on the smaller signed pieces

Slot for another chart on exactly the same armoured bench. The script may
change; the record retains its tray and scale only. Here are local criteria
for the year to use the comparison, and its compatibility with buttons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Dust Supply Emission PIT
open scoped Ac

namespace Dust.Chart

private theorem base_crit_aux {C : Ac} {X Y Z : C} [Abel C]
    {p : Mor X Y} {s : Mor Y X} {q : Mor X Z}
    (h : s ≫ₐ p = aid _) (e : p.ker ≤ q.ker) : p ≫ₐ s ≫ₐ q = q := by
  rw [← Mor.seq_assoc]
  apply Mor.ext
  intro x
  rw [Mor.seq_apply]
  apply Mor.ker_le_ker_iff.mp e
  rw [← Mor.seq_apply, Mor.seq_assoc, h, Mor.seq_aid]

theorem base_crit {K : Ac.{0}} [Tensor K] {m : Mill K Badge} (L : Armor)
    {G : TFun K L.B.N} {B} {u z : Chart m G}
    (hu : u.Valid B) {A} (a : A ⊆ B)
    (e : ∀ v, ((L.eye v).eval.map (u.π A)).ker ≤ ((L.eye v).eval.map (z.π A)).ker) :
    u.π A ≫ₐ u.baseHem z A = z.π A := by
  apply L.joint
  intro v
  rw [baseHem]
  erw [AF.map_seq, AF.map_seq]
  refine base_crit_aux ?_ (e v)
  erw [← AF.map_seq, hu.quotient.split a, AF.map_aid]

end Dust.Chart

@[instance_reducible]
def Script.Record.recite {S T : Script} (m : S.Record) (n : T.Plan) : T.Record :=
  { m with plan := n }

@[instance_reducible]
def Theme.Records.recite {I : Type} {S T : Theme I} (m : S.Records)
    (n : ∀ i, (T i).Plan) : T.Records :=
  fun i => (m i).recite (n i)

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}

namespace Costume

section
variable {S T : Script} (x : Costume E S)

abbrev Facing (T : Script) :=
  ∀ b : T.Record, Chart (E.mill b.tray) x.wire

@[instance_reducible]
def faceWith (y : x.Facing T) : Costume E T := { x with chart := y }

variable (y : x.Facing T) (m : S.Record) (n : T.Plan)

def embroidery : Filament (x.gear m) ((x.faceWith y).gear (m.recite n)) :=
  ⟨(x.chart m).stitch (y (m.recite n)) m.tray⟩

abbrev Hemmed := (x.chart m).Hemmed (y (m.recite n)) m.tray.badges

variable {x y m n}

variable [ChartKit]

omit [ChartKit] in
private theorem post_post {C : Ac} [Tensor C] {X Y Z : C} (v : Spigot X)
    {a : Mor X Y} {b : Mor Y Z} {c : Mor X Z} (h : a ≫ₐ b = c) :
    (v.post a).post b = v.post c := by
  subst c
  simp only [Spigot.post, wr_seq, Mor.seq_assoc]

theorem Hemmed.posts (h : x.Hemmed y m n) (names : m.tray.Names)
    {A} (a : A ⊆ m.tray.kit.tokens) (v) (hv : x.mint m A v) :
    (x.faceWith y).mint (m.recite n) A (v.post ((x.embroidery y m n).app (deg A))) := by
  obtain ⟨p,w,hw,rfl⟩ := hv
  exact ⟨p,w,hw,(post_post _ (h.stitch_bill names a (p.dust m.tray))).symm⟩

theorem Hemmed.law (h : x.Hemmed y m n) (names : m.tray.Names) :
    (x.embroidery y m n).Law :=
  ⟨h.stitch_unit names, h.stitch_mul names⟩

end

namespace Yearly

variable {I : Type} {S T : Theme I} (x : Yearly E S)

abbrev Facing (T : Theme I) := ∀ i, (x i).Facing (T i)

@[instance_reducible]
def faceWith (y : x.Facing T) : Yearly E T := fun i => (x i).faceWith (y i)

end Yearly
end Costume

/-- Station comparison at a tie on a shared armoured bench. -/
structure HemKnot (E : Costumer K) {I : Type} (S T : Theme I) where
  lhs : Costume.Yearly E S
  view : ∀ i, (lhs i).View
  y : lhs.Facing T
  m : S.Records
  plan : ∀ i, (T i).Plan

namespace HemKnot

variable {I : Type} {S T : Theme I} (k : HemKnot E S T)

abbrev rhs : Costume.Yearly E T := k.lhs.faceWith k.y
abbrev n := k.m.recite k.plan
abbrev old := k.lhs.years k.view
abbrev fresh := k.rhs.years k.view
abbrev oldPolicy := k.lhs.buttons k.view
abbrev freshPolicy := k.rhs.buttons k.view

abbrev M := k.old.machine k.m
abbrev gears : k.M.Gearing := (k.fresh.machine k.n).R

def seam : k.M.Seam k.gears :=
  fun i => (k.lhs i).embroidery (k.y i) (k.m i) (k.plan i)

def Hemmed (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, (k.lhs i).Hemmed (k.y i) (k.m i) (k.plan i)

variable [ChartKit] {U : UFrame I} {k}

theorem Hemmed.works (h : k.Hemmed U)
    (e : ∀ᶠ i in U.f, (k.m i).Sound) (F : Face) :
    k.seam.Works (k.m.station U F) := by
  filter_upwards [h,e] with i hi ei
  exact ⟨hi.law ei.names, hi.stitch_split ei.names,
    fun A a p => hi.stitch_iso ei.names a (p.dust _)⟩

theorem Hemmed.posts (h : k.Hemmed U)
    (e : ∀ᶠ i in U.f, (k.m i).Sound) :
    ∀ᶠ i in U.f, ∀ A ⊆ (k.m i).tray.kit.tokens,
      ∀ v, k.oldPolicy i (k.m i) A v →
        k.freshPolicy i (k.n i) A (v.post ((k.seam i).app (deg A))) := by
  filter_upwards [h,e] with i hi ei A a
  exact hi.posts ei.names a

end HemKnot
end OAI.NumberTheory.Langlands.LatticeModifications
