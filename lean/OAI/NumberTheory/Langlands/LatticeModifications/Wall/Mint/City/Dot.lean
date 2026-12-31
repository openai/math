module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Speck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Run
public import OAI.NumberTheory.Langlands.AG.Dormant.Fuel

/-! # A clock for small-scale detection -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  [GD.FloorAPI R.k] [ChartedAPI R.k]

variable (C) in
structure Dot (b : Prop) where
  i : C.Site
  z : i.Q.Pixel
  P : i.Q.desk.Poly
  h : Speck i z P
  mode : Set.univ ⊆ (i.spot z).cap ↔ b

variable {b : Prop}

namespace Dot
variable (d : C.Dot b)

abbrev Rng := Run d.i d.z.set

def glow : d.Rng := run _ _ d.P

omit [GD.FloorAPI R.k] [ChartedAPI R.k] in
lemma lit : d.glow ≠ 0 := mt run_zero.mp d.h.fails

@[instance_reducible] def pane (n : ℕ) : Pane R.k where
  space := d.z.space
  gd := d.z.gd
  floor := (C.battalion.floor d.i).pixel d.z
  cap := (d.i.spot d.z).cap
  closed := (d.i.spot d.z).closed
  stable := (d.i.spot d.z).stable
  Haze := Speck.haze _ d.P
  empty := ⟨⊥,.empty,rfl⟩
  union := by rintro _ _ ⟨t,h,rfl⟩ ⟨u,g,rfl⟩; exact ⟨t ⊔ u,h.union g,rfl⟩
  hazy := by rintro _ ⟨t,_,rfl⟩; exact t.closed.preimage (continuous_ptMap _)
  thin := d.h.thin
  measured := (measured d.i d.z).toAddSubgroup.comap RealCoeff.of
  V := d.Rng
  price L := (n.factorial : ℚ)⁻¹ • price d.i d.z (EPicR.cls L) ^ n

variable (n : ℕ)

lemma strict : Strict (d.pane n) :=
  ⟨d.h.ne,fun c h e => ⟨_,d.h.hazy c h e,Set.Subset.rfl⟩⟩

lemma slim (h : ¬b) : (d.pane n).Thin (d.pane n).cap :=
  (d.strict n).thin (d.pane n).closed (d.pane n).stable (fun e => h (d.mode.mp e.ge))

def shift {e : C.Dot b} (f : C.Road d.i e.i)
    (a : e.z ≤ f.pixel d.z) (g : e.P = f.poly d.P) :
    Rise (d.pane n) (e.pane n) where
  f := _
  gd := f.toGD a
  cap := (f.focus a).sub
  haze h := show Speck.haze _ e.P _ from g.symm ▸ h.pull f a
  push := (f.read a).toLinearMap.restrictScalars ℚ
  seen := by
    intro _ h
    change EPicR.cls _ ∈ measured e.i e.z
    rw [← EPicR.pull_cls]
    exact f.measures a h
  pay := by
    intro L h
    change EPicR.cls L ∈ measured d.i d.z at h
    change f.read a (_ • price _ _ _ ^ n) = _ • price _ _ _ ^ n
    rw [map_rat_smul,map_pow,f.read_price a h,EPicR.pull_cls]

def go (f : C.Road d.i j) {z} (a : z ≤ f.pixel d.z)
    (h : Speck j z (f.poly d.P)) : C.Dot b :=
  ⟨j,z,_,h, by
    rw [← f.focus_strict a]
    refine Iff.trans ?_ d.mode
    refine ⟨fun l => ?_,fun g _ _ => g trivial⟩
    by_contra e
    have w := d.h.hazy (d.i.spot d.z).closed (d.i.spot d.z).stable (fun r => e r.ge)
    have := h.ne
    obtain ⟨p,m⟩ := (h.thin (w.pull f a)).nonempty
    exact m (l trivial)⟩

end Dot

@[instance_reducible] def scan (C : City S σ T) [C.Flourishes] (b : Prop) (n : ℕ) :
    Clock R.k where
  I := C.Dot b
  pane d := d.pane n
  ticks d e := {u | u.push d.glow = e.glow}
  refl _ := rfl
  comp {_ _ _ _ v} h p := (congrArg v.push h).trans p

variable (d : C.Dot b) (n : ℕ)

abbrev Dot.start : (C.scan b n).I := d

def Dot.tick (f : C.Road d.i j) {z} (a : z ≤ f.pixel d.z)
    (h : Speck j z (f.poly d.P)) :
    Tick (d.start n) ((d.go f a h).start n) :=
  ⟨d.shift n f a rfl,rfl⟩

lemma extremes : Slim (C.scan b n) ∨ Fat (C.scan b n) := by
  by_cases h : b
  · exact .inr fun e => Dot.mode e |>.mpr h
  · exact .inl fun e => Dot.slim e n h

lemma Dot.no_tick (e) (u : Tick (d.start n) e) : u.push d.glow ≠ 0 := by
  intro h
  exact Dot.lit e ((Eq.symm u.mem).trans h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
