module

public import OAI.NumberTheory.Langlands.LatticeModifications.Freeze
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Dais
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray.Placement

/-!
# Registering the annual centers

Use any choice at a small fixed precision. Later costs can probe even at
depths beyond this precision. The tray mark is registered exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {v : I → Venue l y} {z : ℕ} {h : Neutral l.perm ((y z).profile false).word}

open Filter Drift

structure Register (U : UFrame I) (T : Tray l ((y z).one false h))
    (w : S.clock.Panel → ℝ) (d' : ℝ) (fs : T.ι → Fleck v z) : Prop where
  weight (j) : (fs j).blot.w = w
  foot (j) : (fs j).blot.foot l = T.foot j
  focus (j) : (fs j).Focus U (radio (T.root j)) d'

variable {T : Tray l ((y z).one false h)}
local notation "qu " i:max => Venue.quake (v i) z
local notation "Patches " i:max => T.ι → SeedPatch (qu i) false

lemma register {f : Fleck v z}
    (ord : (y z).Ordinary) {m : T.ι} {d'} (foot : f.blot.foot l = T.foot m)
    (acc : f.Focus U (radio (T.root m)) d') :
    ∃ fs, Register U T f.blot.w d' fs ∧ fs m = f := by
  classical


  let good i := TagSynch d' ((v i).tag z) (fun _ => Tag.residual _ _)
  choose P placed using fun i (hi : good i) =>
    T.exists_placed (q := (v i).quake z) (s := false) (h := h)
      (Scope.Quake.ordinary_complete ord) acc.pos hi
  have h j : ∃ g : Fleck v z, g.blot.w = f.blot.w ∧ g.blot.foot l = T.foot j ∧
      g.Focus U (radio (T.root j)) d' ∧ (j = m → g = f) := by
    by_cases e : j = m
    · subst j; exact ⟨f,rfl,foot,acc,fun _ => rfl⟩
    refine ⟨⟨⟨_, (T.foot j).mask,(T.foot j).base⟩, fun i =>
      if hi : good i then some ((P i hi j).root.center.string false) else none⟩,
      rfl,rfl,⟨acc.pos,acc.tags,?_⟩,fun k => (e k).elim⟩
    filter_upwards [acc.tags] with i hi
    exact ⟨_,dite_eq_left (show good i from hi),(placed i hi).synch j⟩
  choose fs a b c e using h
  exact ⟨fs,⟨a,b,c⟩,e m rfl⟩


namespace Register
variable {w d'} {fs : T.ι → Fleck v z}
  (a : Register U T w d' fs)
include a

lemma light {A V} (sp : T.Spaced A V) (j) :
    (fs j).FirstLight U (radio (T.root j)) := by
  refine ⟨?_,_,(a.focus j).pos,?_⟩
  · unfold Blot.Reads
    rw [a.foot,l.dayK_radio]
    exact sp.reads j
  filter_upwards [(a.focus j).center] with i hi
  obtain ⟨x,p,c⟩ := hi
  exact ⟨x,p,c.symm⟩

lemma placed (ord : (y z).Ordinary) (m : T.ι) :
    ∀ᶠ i in U.f, ∃ P : Patches i,
      T.Placed (q := qu i) (s := false) (h := h) P d' ∧
      ∀ j, (P j).root.center.string false ∈ (fs j).center i := by
  filter_upwards [eventually_all.mpr (fun j => (a.focus j).center)] with i hi
  choose x p c using hi
  obtain ⟨P,hP,e⟩ := Tray.exists_placed_from (q := qu i) (s := false) (h := h)
    (Scope.Quake.ordinary_complete ord) (a.focus m).pos (r := T) x c
  exact ⟨P,hP,fun j => e j ▸ p j⟩


lemma trace (j) : (fs j).blot.trace = (T.foot j).trace :=
  congrArg (·.trace) (a.foot j)

lemma area (j) : (fs j).blot.area = (T.foot j).area :=
  congrArg (·.area) (a.foot j)

lemma zone {i} {P : Patches i} (placed : T.Placed (q := qu i) (s := false) (h := h) P d')
    (ahead : (qu i).Ahead) (nw : S.clock.Native p ((y z).order false) w)
    {u : ℝ} (hu : 0 < u) (j : T.ι)
    (center : (P j).root.center.string false ∈ (fs j).center i) :
    (P j).room u (S.clock.spreadAxes w) = (fs j).zone i u := by
  rw [(fs j).zone_of center]
  ext x
  change x ∈ (P j).root.shell _ ∧ x.label ∈ _ ↔
    (qu i).Contact (fs j).blot.w u _ _ ∧ x.label ∈ (fs j).blot.trace
  rw [a.weight, ahead.shell_contact nw hu, a.trace, placed.addr, placed.mask]
  rfl


lemma thaw {d : ℝ} (le : ∀ j, d * ((y z).arr false).boxSpeed p w j ≤ d') :
    ∀ᶠ i in U.f, ∀ x, T.Freeze (q := qu i) (h := h) w d x →
      ∃ j, ∃ g : l.Window, g.1 = 1 ∧ x.window g ∈ (fs j).zone i d := by
  filter_upwards [eventually_all.mpr (fun j => (a.focus j).center)] with i hi x hx
  obtain ⟨j,g,hg,lab,k⟩ := hx
  obtain ⟨c,t,r⟩ := hi j
  refine ⟨j,g,hg,c,t,?_,?_⟩
  · have eq : (fun e => ((qu i).arr false).boxSpeed p w e * d) =
        d • ((qu i).arr false).boxSpeed p w := funext fun _ => mul_comm ..
    rw [a.weight, Scope.Quake.Contact, Tags.String.Contact, eq]
    exact ((Tags.String.LinkBox.mono r le).trans k.symm).box
  · rw [a.trace]
    exact lab
end Register
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool
