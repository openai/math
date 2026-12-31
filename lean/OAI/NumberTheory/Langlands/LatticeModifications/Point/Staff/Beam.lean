module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Almanac
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Glints.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow

/-!
# Light service

`InLight` is pose- and rig-local. Independent of later choices of nets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open Garland Rates

variable (d : Dress)
abbrev stock (m) := d.take.stock Badge.chip m
abbrev songs (i) := d.splits.tracks s.r i (s.m d i)

variable {s d} (hd : s.Wears d)

def route : d.price ≃ s.f :=
  (show Armory d.price s.f _ from hd.face ▸ d.armory).badge

abbrev tag (m) (a : (stock d m).Leaf) := route hd a.1

variable (v : PieSeason) {C : Type}
    (F₀ : S.Metar) (u : ℝ) {i : I}
    (r : Engine.Rig S.clock (stock d (s.m d i)) C)

abbrev reel (x : s.sites d i) := r.hire.film (songs s d i x)

abbrev Holds (x : s.sites d i) :=
  x.Inside s.r.x (s.r.micro i) d.hull

structure InLight (T : (dyes s).Plates l) (x : s.sites d i) : Prop where
  mild : Mild T F₀ v.s u
  lit : Lit T v u (tag hd _) r (reel r x)

structure Wired (l : S.Scope p) : Prop where
  kin : l.Kinematics
  det : l.Detection
  lie : S.OkLie

lemma lit (k : Wired l) (h : s.r.Glints d.hull i v.ε)
    {x} (hx : Holds (s := s) (d := d) (i := i) x) {w : l.Window} (hw : w.1 = 1) :
    Lit (plates s ((x.pair hd.slot).window w)) v u (tag hd _) r (reel r x) := by
  intro j
  let a := r.hire.leaf j
  exact h.row k.kin k.det hx hw s.j hd.slot.prop
    _ _ _ (d.splits.sub a.1.prop) (neck s (tag hd _ a)).symm
    (s.side _ (neck s (tag hd _ a))).symm rfl _ a.2 ..

variable {t : Deck s} {T : Patch s} {δ}

lemma Bulletin.first [HaveLocale] (k : Wired l)
    (b : Bulletin t F₀ v.s u T i δ) (h : s.r.Glints d.hull i v.ε)
    {x : s.sites d i} (hx : Holds x) (hm : Morning s i δ (x.pair hd.slot)) :
    InLight hd v F₀ u r (plates s (x.pair hd.slot)) x ∧
    Silent t.b t.iter v.s u (plates s (x.pair hd.slot)) := by
  refine ⟨⟨(b.dawn _ hm).1,?_⟩,(b.dawn _ hm).2⟩
  have eq : plates s ((x.pair hd.slot).window 1) = plates s (x.pair hd.slot) := by
    funext c
    exact congrArg Scope.Quake.Site.plate (((x.pair hd.slot).site false).window_one)
  rw [← eq]
  exact lit hd v u r k h hx rfl

lemma Bulletin.lands (k : Wired l)
    (b : Bulletin t F₀ v.s u T i δ) (h : s.r.Glints d.hull i v.ε)
    {x : s.sites d i} (hx : Holds x) {w a} (hw : landed s T (x.pair hd.slot) w a)

    (le : u / cap v.s ≤ a) :
    InLight hd v F₀ u r (plates s ((x.pair hd.slot).window w)) x :=
  ⟨b.mild _ _ _ hw le, lit hd v u r k h hx hw.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
