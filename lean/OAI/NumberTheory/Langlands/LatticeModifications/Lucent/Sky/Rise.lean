module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Flight

/-!
# Rising to the thin window
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


namespace Sky

open CategoryTheory.Langlands

open scoped Ac
universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]

variable (P : Depot I) (v : Viewport U) (X : Aerial C)

/-- Depot upstairs. -/
abbrev deck : Depot (T × I) := P.reindex Prod.snd

/-- Window upstairs. -/
abbrev high := e.viewport v

/-- Cuts there. -/
abbrev Layer := Sb ((deck P).base (high v) (X.outer W))

abbrev rise (x : T → P.Pic v X) : Layer P v X :=
  e.zoom.see (X.sound v) (P.bus v X) x

abbrev pushUp (x : P.Pic v X) : Layer P v X := rise P v X (fun _ => x)

lemma rise_mono {x y : T → P.Pic v X} (h : ∀ᶠ i in W.f, x i ≤ y i) :
    rise P v X x ≤ rise P v X y :=
  e.zoom.see_mono h

variable (x y : T → P.Pic v X)

lemma rise_sup : rise P v X (fun i => x i ⊔ y i) = rise P v X x ⊔ rise P v X y :=
  e.zoom.see_sup ..

lemma rise_inf : rise P v X (fun i => x i ⊓ y i) = rise P v X x ⊓ rise P v X y :=
  e.zoom.see_inf ..

lemma rise_bot : rise P v X (fun _ => ⊥) = ⊥ := e.zoom.see_bot

lemma rise_eGap : Tendsto (fun i => ENNReal.ofReal (gap (x i) (y i) / e.η i)) W.f
    (𝓝 ((elen _).eGap (rise P v X x) (rise P v X y))) :=
  e.zoom.see_eGap ..

lemma rise_gap {x y : T → P.Pic v X}
    (h : (elen _).eGap (rise P v X x) (rise P v X y) ≠ ⊤) :
    Tendsto (fun i => gap (x i) (y i) / e.η i) W.f
      (𝓝 (((elen _).eGap (rise P v X x) (rise P v X y)).toReal)) :=
  e.zoom.see_gap _ _ h

lemma rise_le_iff :
    rise P v X x ≤ rise P v X y ↔
      Tendsto (fun i => gap (x i) (y i) / e.η i) W.f (𝓝 0) :=
  e.zoom.see_le_iff

/-- Depot sliver roll. -/
def roll (A : Aerial (fun ji : T × I => C ji.2)) :
    Mor ((deck P).base (high v) A) ((deck P).base (high v) A) :=
  (A.sound (high v)).map (fun ji => tau (v.width ji.2 * e.s ji.1) _)

lemma rise_roll : (roll P v (X.outer W)).push (rise P v X x) =
    rise P v X (fun i => lower (e.s i) (x i)) :=
  ((e.mix v X).blend_push (X := fun _ => P.bus v X) (fun j => (x j).val)
    (fun j i => tau (v.width i * e.s j) _)).symm

lemma rise_lower (t) :
    (((deck P).shutter (high v) (X.outer W)).op t).push (rise P v X x) =
      rise P v X (fun i => lower (e.η i * t) (x i)) :=
  (e.zoom.see_lower x t).symm

variable {X} {Y Z : Aerial C}

abbrev scent (A : Aerial C) {B : ∀ i, C i}
    (x : T → Sb ((A.sound v).base B)) :=
  (e.mix v A).blend (X := fun _ => B) x

private lemma frame_test {A B D : ∀ i, C i}
    (r : ∀ i, RAM (Sb (A i))ᵒᵈ (Sb (B i))ᵒᵈ (Sb (D i))ᵒᵈ)
    {x y z} (h : ∀ᶠ j in W.f,
      (X.sound v).Test (Y.sound v) (Z.sound v) r (x j) (y j) (z j)) :
    ((X.outer W).sound (high v)).Test ((Y.outer W).sound (high v))
      ((Z.outer W).sound (high v)) (X := fun ji => A ji.2) (Y := fun ji => B ji.2)
      (Z := fun ji => D ji.2) (fun ji => r ji.2) (scent v X x) (scent v Y y) (scent v Z z) := by
  choose! a b c ha hb hc hr using fun j (hj : (X.sound v).Test
    (Y.sound v) (Z.sound v) r (x j) (y j) (z j)) => Sound.test_lift _ _ _ _ hj
  unfold scent
  rw [← (e.mix v X).blend_congr (X := fun _ => A) (h.mono ha),
    ← (e.mix v Y).blend_congr (X := fun _ => B) (h.mono hb),
    ← (e.mix v Z).blend_congr (X := fun _ => D) (h.mono hc),
    Sound.Mix.blend_sub, Sound.Mix.blend_sub, Sound.Mix.blend_sub]
  apply Sound.test_sub
  exact (W.eventually_prod).mpr (h.mono fun j hj => .of_forall (hr j hj))

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]


section
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

variable (s : Aerial.Sends X Y Z)

lemma rise_test {x y z} (h : ∀ᶠ j in W.f, (P.split v s).Sees (x j) (y j) (z j)) :
    ((deck P).split (high v) (s.outer W)).Test
      (rise P v X x) (rise P v Y y) (rise P v Z z) :=
  frame_test v (X := X) (Y := Y) (Z := Z) _ (x := fun j => (x j).val)
    (y := fun j => (y j).val) (z := fun j => (z j).val) h

lemma rise_line {x y z} (h : (s.split v).Test x y z) :
    ((s.outer W).split (high v)).Test (e.see v X x) (e.see v Y y) (e.see v Z z) :=
  frame_test v (X := X) (Y := Y) (Z := Z) (s.raw v) (x := fun _ => x)
    (y := fun _ => y) (z := fun _ => z) (.of_forall fun _ => h)

end

/-- Extend power into the thin window. -/
def tower (a : X.Watt) : (X.outer W).Watt where
  target := a.target.outer W
  gain := ⟨fun ji => a.gain.bundle ji.2, fun ji => a.gain.pos ji.2⟩
  plug ji := a.plug ji.2
  unit ji := a.unit ji.2

def feed (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (f : a.gain.Feeds b.gain c.gain) :
    (tower a).gain.Feeds (tower b).gain (tower c).gain where
  feed ji := f.feed ji.2

/- Sending by `tower` and `feed` over an outer Sends is
definitionally outer of sending. -/

variable [∀ i, Subsingleton (Eval (C i))]


lemma play_scent (a : X.Watt) (x : T → Sb (P.base v X)) :
    ((deck P).cord (high v) (tower a)).play (scent v X x) =
      scent v a.target (fun j => (P.cord v a).play (x j)) := by
  obtain ⟨p, rfl⟩ : ∃ p : T → ∀ i, Sb (P.bus v X i), x = fun j => P.sub v X (p j) := by
    choose p hp using fun j => (X.sound v).sub_surjective (x j)
    exact ⟨p, (funext hp).symm⟩
  simp only [scent, Depot.sub]
  erw [Sound.Mix.blend_sub, Cord.play_sub,
    show (fun j => (P.cord v a).play ((X.sound v).sub (p j))) = _
      from funext fun j => (P.cord v a).play_sub (p j),
    Sound.Mix.blend_sub]
  rfl

lemma play_rise (a : X.Watt) (x : T → P.Pic v X) :
    ((deck P).cord (high v) (tower a)).play (rise P v X x) =
      rise P v a.target (fun j => (P.cord v a).record (x j)) :=
  play_scent P v a (fun j => (x j).val)

end Sky

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
