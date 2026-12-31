module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Spindle
import Mathlib.Tactic.Linarith

/-!
# Mixed-tie test over a palette of primitives

Paper 4 "jets": apply `Glow` to the ordinary tie system at
depths d=1 to D. Primitive prices in base units u.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Insertion Wall

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]

def Flare.cut (f : Flare I) (d : ℝ) (_ : Unit) (i : I) :=
  d * (f.t i + 1)

structure Kettle (w : Bean X B I) (f : Flare I) where
  u : ℝ
  P : ℝ
  m : Unit → B → ℝ
  trial {d} : d ∈ Set.Icc 1 f.D → w.Trial (f.cut d) (d/4) P u
  mix : Bean.Mix m
  law : w.Law

namespace Kettle
variable {w : Bean X B I} {f : Flare I} (k : Kettle w f)

def x (z : X) : I → ℝ := w.blend k.m k.u z ()

omit [Fintype I] in
lemma loft (f : Flare I) : 1 ≤ f.D := (by norm_num : (1:ℝ) ≤ 2).trans f.vast

omit [Fintype I] in
lemma money : 0 < k.u := (k.trial ⟨le_rfl,loft f⟩).money

def ready (z : X) (d : ℝ) : w.Node → I → Prop :=
  w.ready (f.cut d) k.P k.u z

omit [Fintype I] in
lemma test (z : X) {d} (r : d ∈ Set.Icc 1 f.D) :
    w.F.Test (f.cut d) (d/4) w.K (w.blend k.m k.u z) (k.ready z d) :=
  k.law.test (k.trial r) (k.mix.between k.money z)

lemma glow (z) : f.Glow (k.x z) (f.base (k.x z)) := by
  let t := k.test z ⟨le_rfl,loft f⟩
  exact f.glow (t.values ()) (t.unit ())

def buds (z : X) (d : ℝ) : Finset (Unit × I) :=
  Forest.near (f.cut d) (w.blend k.m k.u z) (d/4)

variable {z : X} {d : ℝ}

lemma bud {i} (h : f.near (k.x z) d i) : ((),i) ∈ k.buds z d := by
  refine (Forest.mem_near () i).mpr (fun j ↦ ?_)
  dsimp only [Flare.cut]
  have a := h j
  unfold x at a
  linarith only [a]

lemma petals (d) (r : d ∈ Set.Icc 1 f.D) :
    (∀ i, f.near (k.x z) d i → i ∈ (k.buds z d).image Prod.snd) ∧
      ((k.buds z d).image Prod.snd).card ≤ w.F.r + 1 := by
  refine ⟨fun i h ↦ Finset.mem_image.mpr ⟨_,k.bud h,rfl⟩,Finset.card_image_le.trans ?_⟩
  simpa only [buds, Fintype.card_unit] using (k.test z r).card_near

/-- An extreme bloom, hence available for all forest pricing. -/
def bloom (z : X) (d : ℝ) :=
  (k.buds z d).card = w.F.r + 1

lemma of_petals (e : ((k.buds z d).image Prod.snd).card = w.F.r + 1) :
    k.bloom z d := by
  have inj : Function.Injective (Prod.snd : Unit × I → I) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
    exact fun h ↦ Prod.ext rfl h
  rw [Finset.card_image_of_injective _ inj] at e
  exact e

variable {J : Type*} [LinearOrder J] [Fintype J] (s : Flare.Shifted f J)

lemma regular (z) : (s.grid (k.x z)).Regular w.F.r s.τ :=
  s.regular (k.glow _) _ k.petals

lemma high [Nonempty J] (c : Chamber w.F.r ((s.grid (k.x z)).close s.τ))
    (h : Shade.tip ∉ colors ((s.grid (k.x z)).close s.τ)) :
    f.base (k.x z) ≤ 0 ∧ k.bloom z 1 := by
  obtain ⟨q,a⟩ := s.wave (k.glow _) _ k.petals c h
  exact ⟨q,k.of_petals a⟩

lemma low [Nonempty J] (d : 0 < w.F.r) {A : J → Finset (Shade I)}
    (ch : Chamber w.F.r A)
    (cheap : (s.grid (k.x z)).penalty A * (w.F.r+1) ≤ f.D * f.slack / 2)
    (l : Shade.tip ∈ colors A) :
    0 < f.base (k.x z) ∧ k.bloom z f.D := by
  obtain ⟨g,_,a⟩ := s.echo (k.glow _) d ch cheap l _
    (k.petals _ ⟨loft f,le_rfl⟩)
  exact ⟨g,k.of_petals a⟩

lemma guard (r : d ∈ Set.Icc 1 f.D) {i}
    (h : f.near (k.x z) d i) :
    ∀ b, w.Guard z b i :=
  k.law.guard (k.trial r) (k.mix.between k.money z) (k.bud h)

def Buff (_k : Kettle w f) (z : X) (c : Shade I) :=
  (∀ b, w.Guard z b c.idx) ∧ (f.plug c ≠ 0 → ∀ b, w.Guard z b ⊤)

lemma buff {c} (h : f.hot (k.x z) (f.base (k.x z)) c) : k.Buff z c := by
  let g := k.glow z
  rcases le_total (f.base (k.x z)) 0 with a|a
  · refine ⟨k.guard ⟨le_rfl,loft f⟩ (g.high a h),fun ne ↦
      k.guard ⟨le_rfl,loft f⟩ (g.high_top a ?_)⟩
    cases c with
    | hi => simp [Flare.plug,Flare.mul] at ne
    | lo => exact g.bright h
    | tip => exact (Flare.Glow.no_tip a h).elim
  have r : f.base (k.x z)+1 ∈ Set.Icc 1 f.D :=
    ⟨le_add_of_nonneg_left a,by linarith only [g.top]⟩
  have u : f.base (k.x z)+1 ≤ _ :=
    le_add_of_nonneg_right f.small.le
  exact ⟨k.guard r (g.low a le_rfl u h), fun _ ↦ k.guard r (g.low_top a le_rfl u)⟩

lemma wide_buff (d : 0 < w.F.r) {A : J → Finset (Shade I)}
    (ch : Chamber w.F.r A)
    (cheap : (s.grid (k.x z)).penalty A * (w.F.r+1) ≤ f.D * f.slack / 2)
    (l : Shade.tip ∈ colors A) {c} (h : c ∈ colors A) :
    k.Buff z c := by
  let g := k.glow z
  have ok : ∀ c, c ∈ colors A → ∀ b, w.Guard z b c.idx := fun _ m ↦
    k.guard ⟨loft f,le_rfl⟩ (g.reads (s.written g d ch cheap _ l) (s.written g d ch cheap _ m))
  exact ⟨ok _ h,fun _ ↦ ok _ l⟩
