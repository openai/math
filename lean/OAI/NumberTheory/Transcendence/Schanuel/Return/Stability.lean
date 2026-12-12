module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

/-!
# RotationTree stability

Here we decompose the script action on objects using
variable-parameter chords (`vgeo`), relabel and Disc centers.
Preservation principle `paint_rel`.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Filter
open scoped Alphabet unitInterval

namespace Growth

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

namespace StateFamily

def vgeo (x y : StateFamily B X) (t : ι → I) : StateFamily B X :=
  fun i => chord (x i) (y i) (t i)

omit [∀ i, Alphabet (X i)] in
theorem Caps.vgeo {l u : ℝ} {x y : StateFamily B X}
    (hx : Caps l u x) (hy : Caps l u y) (t : ι → I) :
    Caps l u (vgeo x y t) :=
  (hx.and hy).mono fun _ h => h.1.chord h.2 _

section
omit [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable {x x' y y' : StateFamily B X} {z z' : StateFamily B Y}

omit [∀ i, AddCommGroup (X i)] in
theorem defect_vgeo_zero {f : ∀ i, X i → Y i} (h : defect f x z = 0)
    (h' : defect f x' z' = 0) (t : ι → I) :
    defect f (vgeo x x' t) (vgeo z z' t) = 0 := by
  apply le_antisymm _ (defect_nonneg ..)
  apply le_trans (b := defect f x z + defect f x' z')
  · unfold defect
    rw [← Scale.eval_add]
    apply B.eval_mono
    refine .of_forall fun i => (StateSpace.defect_chord ..).trans ?_
    exact add_le_add
      (mul_le_of_le_one_left (StateSpace.defect_nonneg ..) (sub_le_self _ (t i).2.1))
      (mul_le_of_le_one_left (StateSpace.defect_nonneg ..) (t i).2.2)
  · rw [h, h', add_zero]

theorem Equivalent.vgeo (hx : x.Equivalent x') (hy : y.Equivalent y') (t : ι → I) :
    (vgeo x y t).Equivalent (vgeo x' y' t) :=
  ⟨defect_vgeo_zero hx.le hy.le _, defect_vgeo_zero hx.ge hy.ge _⟩

theorem Admissible.vgeo (hx : x.Admissible) (hy : y.Admissible) (t : ι → I) :
    (vgeo x y t).Admissible where
  bounded := by
    obtain ⟨_,_,hc,hd⟩ := hx.bounded.pair hy.bounded
    exact ⟨_,_,hc.vgeo hd t⟩
  self_id := (hx.equivalent.vgeo hy.equivalent t).le
  self_neg := defect_vgeo_zero hx.self_neg hy.self_neg _

end
end StateFamily

variable {x x' : StateFamily B X} {a a' : LimitState B X}

def LimitState.vgeo (a a' : LimitState B X) (t : ι → I) : LimitState B X :=
  (a.rep.vgeo a'.rep t).obj

theorem StateFamily.Represents.vgeo (hx : x.Represents a) (hx' : x'.Represents a') (t : ι → I) :
    (x.vgeo x' t).Represents (a.vgeo a' t) :=
  (a.live_rep.vgeo a'.live_rep t).represents.congr (hx.live.vgeo hx'.live t)
    ((hx.equivalent a.represents).vgeo (hx'.equivalent a'.represents) t)

namespace LimitState

theorem Map.vgeo {f : ∀ i, X i → Y i} {b b' : LimitState B Y}
    (h : Map f a b) (h' : Map f a' b') (t : ι → I) :
    Map f (vgeo a a' t) (vgeo b b' t) := by
  refine ⟨h.quasi, ?_⟩
  rw [← (a.represents.vgeo a'.represents t).defect_eq (b.represents.vgeo b'.represents t) h.quasi]
  exact StateFamily.defect_vgeo_zero h.vanishes h'.vanishes _

theorem vgeo_mono {b b' : LimitState B X} (h : a ≤ b) (h' : a' ≤ b') (t : ι → I) :
    vgeo a a' t ≤ vgeo b b' t :=
  map_id_iff.mp ((map_id_iff.mpr h).vgeo (map_id_iff.mpr h') t)

@[simp] theorem vgeo_self (a : LimitState B X) (t : ι → I) : vgeo a a t = a :=
  (a.represents.vgeo a.represents t).unique a.represents (funext fun _ => chord_same ..)

@[simp] theorem vgeo_const (a b : LimitState B X) (t : I) : vgeo a b (fun _ => t) = geo a b t :=
  (a.represents.vgeo b.represents _).unique (a.represents.geo b.represents t) rfl

theorem vgeo_le {b : LimitState B X} (h : a ≤ b) (h' : a' ≤ b) (t : ι → I) :
    vgeo a a' t ≤ b := by simpa using vgeo_mono h h' t

theorem le_vgeo {b : LimitState B X} (h : b ≤ a) (h' : b ≤ a') (t : ι → I) :
    b ≤ vgeo a a' t := by simpa using vgeo_mono h h' t

theorem Band.vgeo {l u} (ha : Band l u a) (ha' : Band l u a') (t : ι → I) :
    Band l u (vgeo a a' t) :=
  ⟨ha.ordered, le_vgeo ha.lower ha'.lower _, vgeo_le ha.upper ha'.upper _⟩

end LimitState
end Growth

open Growth

/-! ## Decomposition of paint -/

namespace Return

variable {ι α β : Type} {B : ScaledFamily ι} {n : ι → ℕ}
variable [StateSpace.Facts] [Finite α] [Finite β]
local notation "X" => Register B n (α ⊕ α)
local notation "Y" => Register B n (β ⊕ β)

def rotor (g : ι → GaussianGL) (x : X) : X :=
  LimitState.relabel (fun i => rotorAct _ _ (g i)) x

theorem rotor_band {l u} (g : ι → GaussianGL) {x : X} (h : LimitState.Band l u x) :
    LimitState.Band l u (rotor g x) :=
  h.relabel (.addEquiv (fun i => rotorAdd _ _ (g i)))

theorem rotor_represents (g : ι → GaussianGL)
    {a : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} {x : X} (h : a.Represents x) :
    StateFamily.Represents (fun i => Circuit.run (rotorAct _ _ (g i)) (a i)) (rotor g x) :=
  h.run (fun i => rotorAdd _ _ (g i))

theorem paint_comp (p q : RotationTree ι GaussianGL) (x : X) :
    paint (p.comp q) x = paint p (paint q x) :=
  (paint_represents _ x.represents).unique (paint_represents _ (paint_represents _ x.represents)) (by
    funext i; rw [paintRaw_apply, paintRaw_apply, paintRaw_apply, RotationTree.comp_run])

theorem paint_mix (p q : RotationTree ι GaussianGL) (t : ι → I) (x : X) :
    paint (p.mix q t) x = LimitState.vgeo (paint p x) (paint q x) t :=
  (paint_represents _ x.represents).unique ((paint_represents _ x.represents).vgeo (paint_represents _ x.represents) t) (by
    funext i; rw [paintRaw_apply, StateFamily.vgeo, paintRaw_apply, paintRaw_apply, RotationTree.mix_run])

/-- Boundary profile for a brush. -/
def stroke (b : ι → BoundaryRotation GaussianGL) (x : X) (z : ι → Circle) : X :=
  LimitState.vgeo x (rotor (fun i => (b i).g (z i)) x) (fun i => (b i).a (z i))

theorem stroke_extendBoundary (b : ι → BoundaryRotation GaussianGL) {x : X} (hx : LimitState.Band 0 1 x) :
    HasContinuousRep (stroke b x) ∧ extendBoundary (stroke b x) 0 = paint (.brush b) x := by
  obtain ⟨a, ha, hc⟩ := hx.exists_everywhere
  let u := fun i => (b i).boundary (fun g => Circuit.run (rotorAct _ _ g)) (a i)
  have cap (i z) : StateSpace.Caps 0 1 (u i z) := by
    let g := rotorAdd (n i) α ((b i).g z)
    exact (hc i).chord ((hc i).run g) _
  have represents (ζ) : StateFamily.Represents (fun i => u i (ζ i)) (stroke b x ζ) :=
    ha.vgeo (rotor_represents _ ha) _
  refine ⟨⟨fun i => u i, fun i => (u i).continuous, cap, represents⟩, ?_⟩
  apply (StateFamily.represents_extendBoundary_zero u cap represents).unique (paint_represents (.brush b) ha)
  funext i
  rw [paintRaw_apply, RotationTree.brush_run]
  rfl

theorem brush_disc (b : ι → BoundaryRotation GaussianGL) {x : X} (hx : LimitState.Band 0 1 x) :
    ∃ u : (ι → ClosedUnitDisc) → X, Disc u ∧
      (∀ z, u (rim z) = stroke b x z) ∧ u 0 = paint (.brush b) x :=
  let ⟨hc, e⟩ := stroke_extendBoundary b hx
  ⟨_, hc.disc_extendBoundary, hc.extendBoundary_rim, e⟩

variable {ok : (ι → GaussianGL) → Prop}

/-- Joint action of a script preserves a Disc-geodesically closed invariant,
given initial caps [0,1] and stability under the chosen allowable class of rotations. -/
theorem paint_rel (R : X → Y → Prop)
    (hr : ∀ {g x y}, ok g → R x y → R (rotor g x) (rotor g y))
    (hc : ∀ {x y x' y'}, R x y → R x' y' → ∀ t, R (LimitState.vgeo x x' t) (LimitState.vgeo y y' t))
    (hw : ∀ {u v}, Disc u → Disc v → (∀ z, R (u (rim z)) (v (rim z))) → R (u 0) (v 0))
    {p : RotationTree ι GaussianGL} (hp : p.Limited ok) {x y} (hx : LimitState.Band 0 1 x)
    (hy : LimitState.Band 0 1 y) (h : R x y) :
    R (paint p x) (paint p y) := by
  induction p generalizing x y with
  | brush b =>
    obtain ⟨u, du, eu, xu⟩ := brush_disc b hx
    obtain ⟨v, dv, ev, yv⟩ := brush_disc b hy
    rw [← xu, ← yv]
    refine hw du dv fun ζ => ?_
    rw [eu,ev]
    exact hc h (hr (RotationTree.limited_brush.mp hp ζ) h) _
  | comp p q ih jh =>
    rw [paint_comp, paint_comp]
    rw [RotationTree.limited_comp] at hp
    exact ih hp.1 (paint_band q hx) (paint_band q hy) (jh hp.2 hx hy h)
  | mix p q t ih jh =>
    rw [paint_mix, paint_mix]
    rw [RotationTree.limited_mix] at hp
    exact hc (ih hp.1 hx hy h) (jh hp.2 hx hy h) _

theorem paint_prop (P : X → Prop)
    (hr : ∀ {g x}, ok g → P x → P (rotor g x))
    (hc : ∀ {x y}, P x → P y → ∀ t, P (LimitState.vgeo x y t))
    (hw : ∀ {u}, Disc u → (∀ z, P (u (rim z))) → P (u 0))
    {p : RotationTree ι GaussianGL} (hp : p.Limited ok) {x} (hx : LimitState.Band 0 1 x)
    (h : P x) :
    P (paint p x) :=
  paint_rel (fun x _ => P x) (fun ho => hr ho) (fun ha => hc ha) (fun du _ => hw du)
    hp hx hx h

end Return
end OAI.NumberTheory.Transcendence.Schanuel
