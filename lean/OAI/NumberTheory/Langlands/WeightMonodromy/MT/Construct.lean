module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated
public import OAI.NumberTheory.Langlands.EN.Zoom.Zoom
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# Optics from a concrete input

API for the geometric construction in W3 and W5.

* `makeBank C` on any thread input (`G` split and controlled).
* `makeOptic C` when over Cp with normalized tariff.
* `zoomBank B Z` for any valid bank with any zoom of its geometry.
* `zoomOptic C Z` when over Cp as above, using the zoom of `makeOptic`
  (and also providing the residue-field windows).
* Assumption classes `InputAPI` (bank) and `OpticAPI` (optics).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square Thread

variable {G : Geo finiteKit}

section makeBank

variable {K : Type} [Field K] {T : Thermal K}

public structure SeedBankLaw (C : Input T G) (S : ∀ A : AL, Profile → Em G A) : Prop where
  ok : Bank.OK ⟨G, S⟩
  lens (A : AL) {p} (hp : IsTap p) : (S A p).state = C.lens A.lab p

public def seedShade (C : Input T G) :=
  Classical.epsilon (SeedBankLaw C)

@[expose] public def makeBank (C : Input T G) : Bank :=
  ⟨G, seedShade C⟩

end makeBank

public def zoomShade (B : Bank) (Z : Zoom B.geo) (A : AL) (p : Profile) :=
  Classical.epsilon fun x : Em Z.geo A => x.state = Z.cool (B.shade A p).state

@[expose] public section

def zoomBank (B : Bank) (Z : Zoom B.geo) : Bank :=
  ⟨Z.geo, zoomShade B Z⟩

lemma seedShade_spec {K : Type} [Field K] {T : Thermal K} (C : Input T G)
    (h : ∃ S, SeedBankLaw C S) :
    SeedBankLaw C (makeBank C).shade :=
  Classical.epsilon_spec h

lemma zoomShade_spec (B : Bank) (Z : Zoom B.geo) (A : AL) (p : Profile)
    (h : ∃ x : Em Z.geo A, x.state = Z.cool (B.shade A p).state) :
    ((zoomBank B Z).shade A p).state = Z.cool (B.shade A p).state :=
  Classical.epsilon_spec h

/-- Bank-level construction. -/
class InputAPI : Prop where
  seed {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
      [Control G] [Split G] (C : Input T G) : SeedBankLaw C (makeBank C).shade
  zoom_ok (B : Bank) [B.OK] (Z : Zoom B.geo) : (zoomBank B Z).OK
  zoom_shade (B : Bank) [B.OK] (Z : Zoom B.geo) (A : AL) {p} (hp : Reg p) :
    ((zoomBank B Z).shade A p).state = Z.cool (B.shade A p).state

attribute [instance] InputAPI.zoom_ok

section
variable [InputAPI] {K : Type} [Field K] {T : Thermal K} [Control G] [Split G]
    (C : Input T G)

instance makeBank_ok : (makeBank C).OK := (InputAPI.seed C).ok

lemma shade_lens (A : AL) {p} (hp : IsTap p) :
    ((makeBank C).shade A p).state = C.lens A.lab p :=
  (InputAPI.seed C).lens A hp
end

variable {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}

structure RayLaw (C : Input T G) (O : Optic (makeBank C) p .base) : Prop where
  /-- Direct identification of the ordinary window with a sensor. -/
  plain_ray {n} (A : Sample p n) {f} (hf : OFit .base A f) :
    (O.plain A f).state = C.ray (labOf A).lab 0 f (fun _ x => A.lift x)

  /-- A fresh sensor is at least at floor zero. -/
  low (X : L) {q} {y} (hy : T.Slot q y)
      {f} (hf : ∃ I, Narrow (Real.log q) I ∧ Mask f I) :
    LowAll (C.ray X 0 f y) 0

  /-- A sensor at this exposure can read the ordinary window (when the
  sensor is fresh and y sufficiently approximates v). -/
  sees (X : L) {q} {y} (hy : T.Slot q y)
      {n} (A : Sample p n) {f} (hf : OFit .base A f)
      (hn : ∃ I, Narrow (Real.log q) I ∧ Mask f I)
      {d} (hd : EnergyLE f d) (v : X → A)
      (h : ∀ t x, ‖y t x - A.lift (v x)‖ ≤ Real.exp (-d)) :
    Sees (O.plain A f) (C.ray X 0 f y) v

structure ZoomOpticLaw (C : Input T G) (Z : Zoom G)
    (O : Optic (makeBank C) p .base)
    (O' : Optic (zoomBank (makeBank C) Z) p .zoom) : Prop where
  ok : O'.OK

  plain {n} (A : Sample p n) (h : 0 < n) {f} (hf : OFit .zoom A f) :
    Z.ul.Rep (fun i => (O.plain A (Zoom.t i • f)).state) (O'.plain A f).state

  stack (A : Sample p 1) (l : ℕ) {f} (hf : WFit .zoom A l f) :
    Z.ul.Rep (fun i => (O.stack A l (Zoom.t i • f)).state) (O'.stack A l f).state

  /-- Over the residue field a full-width band serves to portray a moving
  baseline. Seeds live on the original geometry (on laws valid for sufficiently
  late Zoom indices), representing the corresponding envelope on the zoomed one. -/
  plain_zero (A : Sample p 0) (y : A → Whole p)
      (hy : ∀ x, Ball.proj p 0 (y x) = A.embed x)
      {q} (hq : IsTap q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a)
      {f a} (hf : Mask f (Set.Icc a (a + A.width))) :
    Z.ul.Rep
      (fun i => C.ray (labOf A).lab (Zoom.t i • q) (Zoom.t i • f) (fun _ x => y x))
      (O'.plain A (f + slab (Set.Icc a (a + A.width)) q)).state

/-- A larger ceiling for a narrow stack, made from ordinary windows. -/
def Query (C : Input T G) (O : Optic (makeBank C) p .base)
    (A : Sample p 1) (l : ℕ) (g : Image) (b : ℝ) : Prop :=
  ∃ q : Fin l → Image, (∀ i, OFit .base A (q i) ∧ TopLE (q i) b) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z,
      O.stack A l (t • g) ≤ z ∧ z ≤ Em.c G _ (t * b) ∧
      ∀ X : L, z.state ⊗ₑ (0 : State G X) =
        C.picture ((labOf (Stack p l A)).lab.prod X) 0 (t • q)
          (fun _ i x => A.lift ((x.1 : Stack p l A).coeff i))

structure QueryLaw (C : Input T G) (O : Optic (makeBank C) p .base) : Prop where
  shell (A : Sample p 1) (l : ℕ) (hw : (l + 2 : ℝ) * Real.log p ≤ A.width)
      {s h : ℝ} (hh : 0 ≤ h)
      (he : h * Real.exp (-s) * (p:ℝ)^l ≤ Real.log p / 2) :
    Query C O A l (slab (Set.Ico s (s + Real.log p)) (fun _ => h)) (2*h)

structure OpticalLaw (C : Input T G) (O : Optic (makeBank C) p .base) : Prop where
  ok : O.OK
  ray : RayLaw C O
  query : QueryLaw C O
  zoom (Z : Zoom G) : ∃ O', ZoomOpticLaw C Z O O'

end

variable {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}

local instance (B : Bank) (m : Mode) : Nonempty (Optic B p m) :=
  ⟨⟨fun _ _ => Em.c _ _ 0, fun _ _ _ => Em.c _ _ 0⟩⟩

public def makeOptic (C : Input T G) : Optic (makeBank C) p .base :=
  Classical.epsilon (OpticalLaw C)

public def zoomOptic (C : Input T G) (Z : Zoom G) : Optic (zoomBank (makeBank C) Z) p .zoom :=
  Classical.epsilon (ZoomOpticLaw C Z (makeOptic C))

public section

lemma makeOptic_spec (C : Input T G) (h : ∃ O, OpticalLaw C O) :
    OpticalLaw C (makeOptic C) :=
  Classical.epsilon_spec h

class OpticAPI : Prop where
  base {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)} {G : Geo finiteKit}
      [Control G] [Split G] (C : Input T G) (r : T.Rated) :
    OpticalLaw C (makeOptic C)

lemma OpticAPI.zoom [OpticAPI] [Control G] [Split G]
    (C : Input T G) (r : T.Rated) (Z : Zoom G) :
    ZoomOpticLaw C Z (makeOptic C) (zoomOptic C Z) :=
  Classical.epsilon_spec ((base C r).zoom Z)

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
