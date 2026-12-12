module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Sound
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ThreeVolumes


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Matrix Equiv Real Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT TensorArrays
open scoped Alphabet unitInterval

/-- Two-branch stamp using every site. -/
def Tagged {l r : PortLayout} (s : PairTag l r) : Prop :=
  ∃ w, (s.stamp (PairTag.both l r)).AllAt w

variable [OperatorBounds]

/-- State with a presenting sequence of generators. -/
structure Slide (F : ThermalInput) (X : Safe F.C.mood) where
  x : Hall F.C X
  rep : BoundedGenerator F.C.mood X.bulk X

namespace Slide

variable {F : ThermalInput} {X Y : Safe F.C.mood}

structure Good (p : Slide F X) : Prop where
  realizes : p.x.val = p.rep.scroll.lat F.C
  vol : vol p.x = 0

/-- Zero volume even at each index. -/
def Zero (p : Slide F X) : Prop :=
  ∀ i, (F.C.wheel i).vol (p.rep.gen i) = 0

def Fine (p : Slide F X) : Prop := p.Good ∧ p.Zero

abbrev pack (p : Slide F X) (q : Slide F Y) : Slide F (X ◇ Y) :=
  ⟨p.x ⊠ q.x, p.rep.pack q.rep⟩

abbrev move (p : Slide F X) (g : X ⇝ Y) : Slide F Y :=
  let q := p.rep.rescale (Pace.fits_of_eq g.twist.bulk_eq)
  ⟨run g p.x, q.push Y g.mat (fun i => g.twist.surj i) g.field⟩

abbrev base (F : ThermalInput) (X : Safe F.C.mood) : Slide F X :=
  ⟨hallO F.C X, BoundedGenerator.wire F.C.mood X 0 (by simpa using Cap.const 0)⟩

open Classical in
def tap (F : ThermalInput) (X : Safe F.C.mood) (a : ℝ) : Slide F X where
  x := F.C.ghz X 0 a
  rep := if 0 < a then (FlagTests.Track.curtainAt X 0 a).briq else (base F X).rep

section
variable (F : ThermalInput) (n : ℕ) {W L H : Type}
  [Finite W] [Nonempty W] [Finite L] [Nonempty L] [Finite H] [Nonempty H]
  (e : W ≃ L × H) (u v : ℝ)

/-- Reading generator: common origin wire for cold part;
two-endpoint taps for positive temperatures. -/
def step : Slide F (F.page n W) :=
  (((tap F (F.page n L) (F.k * u)).pack
    (tap F (F.page n H) (F.k * v))).move
      ((F.sites n).zip L H)).move ((F.sites n).embed e.symm)

lemma step_x : (step F n e u v).x = F.stepRead n e u v := rfl

end

end Slide

/-- Experiment and choice of presentation. -/
structure Console (F : ThermalInput) (X : Safe F.C.mood) where
  input : Bool → Slide F X
  tag : ∀ r : Bool, (input r).rep.Tags (input (!r)).rep
  A : ℝ
  u : ∀ _ : Bool, ∀ i, ℂ → GL (X i) ℂ
  perm : ∀ _ : Bool, ∀ i, Perm (X i)

namespace Console

variable {F : ThermalInput} {X : Safe F.C.mood} (D : Console F X)

/-- The operand generator after gating. -/
abbrev operand (r : Bool) (i : F.ι) (z : ℂ) : Gen (X i) :=
  ((D.input r).rep.gen i).push (D.u r i z).val
    (Matrix.mulVec_surjective_iff_isUnit.mpr (D.u r i z).isUnit)

/-- Switched tensor measuring a call at strike s, first side r. -/
abbrev test (r : Bool) (i : F.ι) (z : ℂ) (s : ℝ) : Gen (X i) :=
  opening (D.operand r i z)
    (Strike.pay (D.operand (!r) i z)
      (exp (-s / F.b.t i)) (Complex.ofReal_ne_zero.mpr (exp_ne_zero _)))
    (D.tag r i)

/-- Volume measurement. -/
def bill (r : Bool) (i : F.ι) (z : ℂ) (s : ℝ) : ℝ :=
  (F.C.wheel i).vol (D.test r i z s)

structure Valid (b : PairedAnnuli) : Prop where
  good (r) : (D.input r).Good
  fits (r) : PairFits F.C.mood (D.tag r)
  polished (r) : b.Polished F X (D.u r) D.A

structure Exact : Prop where
  zero (r) : (D.input r).Zero
  tagged (r i) : Tagged (D.tag r i)

def Aimed (b : PairedAnnuli) : Prop :=
  ∀ r, Accurate F X (fun i => (D.u r i b.root).val) (D.perm r)

def Stable (b : PairedAnnuli) : Prop :=
  ∀ i z, z ∈ b.shell → ∀ w, w ∈ b.shell → z ^ (b.e : ℕ) = w ^ (b.e : ℕ) →
    ∀ r s, D.bill r i z s = D.bill r i w s

abbrev cloud (r i) := (D.tag r i).portLayout

structure Turns (i : F.ι) (z w : ℂ)
    (e : Perm (X i)) (f : ∀ r, Perm (D.cloud r i).port) : Prop where
  conjugate (r) : pm ℂ e * D.u r i z = D.u r i w * pm ℂ e
  isLocal (r) : (D.cloud r i).net.Local (D.cloud r i).net (f r)
  matrix (r s) : (D.test r i z s).mat = (D.test r i w s).mat.submatrix e (f r)
  bill (r s) : D.bill r i z s = D.bill r i w s

def ideal (r : Bool) : Hall F.C X :=
  run (AdmissibleGate.perm (D.perm r)) (D.input r).x

def dtan : ℝ :=
  tangent (hallO F.C X) (D.ideal false) (D.ideal true)

namespace Valid

variable {D} {b : PairedAnnuli} (V : D.Valid b)

/-- Gated state starting partway, anywhere on the shell. -/
def value (r : Bool) (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) (t : I) : Hall F.C X :=
  run ((V.polished r).eval z hz) (chord (hallO F.C X) (D.input r).x t)

/-- Gated state at root, starting at h. -/
abbrev root (r : Bool) :=
  V.value r (fun _ => b.root) (fun _ => b.domain_subset_shell b.root_mem)
    ⟨b.h,b.h_pos.le,b.h_lt.le⟩

/-- Gated state on inner circle, full reading. -/
abbrev phase (θ : F.ι → Circle) (r : Bool) :=
  run ((V.polished r).phase θ) (D.input r).x

end Valid

section Share

/-- Tags with a separate common main wire.
Like amplifying a stamp (`Duo`), here with the tensor factor on the left. -/
abbrev share (m l r : PortLayout) : PairTag (m.prod l) (m.prod r) :=
  let t := PairTag.book l r
  { portLayout := m.prod t.portLayout
    inL := Prod.map id t.inL
    inR := Prod.map id t.inR
    locL _ _ _ h := ⟨h.1, t.locL _ h.2⟩
    locR _ _ _ h := ⟨h.1, t.locR _ h.2⟩
    injL := Function.injective_id.prodMap t.injL
    injR := Function.injective_id.prodMap t.injR
    ne _ _ h := t.ne _ _ (congrArg Prod.snd h) }

end Share

section Experiments

variable {M T E S : Safe F.C.mood}

open Rect

/-- Separate M as a common wire. `T` the rest. -/
@[implicit_reducible]
def build (e : ∀ i, (M ◇ T) i ≃ X i) (t : Bool → Slide F T)
    (A : ℝ) (u : ∀ _ : Bool, ∀ i, ℂ → GL (X i) ℂ) (p : ∀ _ : Bool, ∀ i, Perm (X i)) :
    Console F X where
  input r := ((Slide.base F M).pack (t r)).move (.perm e)
  tag r i := share (.atom 0 (M i)) ((t r).rep.md i) ((t (!r)).rep.md i)
  A := A
  u := u
  perm := p

/-- One external experiment. -/
@[implicit_reducible]
def solo (x : Slide F E) (A : ℝ)
    (u : ∀ i, ℂ → GL (ax M E S i) ℂ)
    (p : ∀ i, Perm (ax M E S i)) :
    Console F (ax M E S) :=
  build (M := M) (fun _ => (prodAssoc ..).symm)
    (fun _ => x.pack (Slide.base F S))
    A (fun r => cond r u 1) (fun r => cond r p 1)

/-- Two external rectangle experiment. -/
@[implicit_reducible]
def twin (x xh xj : Slide F E) (A : ℝ)
    (u : ∀ i, ℂ → GL (ax M E S i) ℂ)
    (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i)) :
    Console F (page M E S) :=
  let s := Slide.base F S
  build (M := M) (fun _ =>
    (prodAssoc ..).symm.trans (prodCongr (prodAssoc ..).symm (.refl _)))
    (fun r => ((cond r xh x).pack s).pack ((cond r x xj).pack s))
    A (fun r i z => op (u i z) (g i) r) (fun r i => opPerm (p i) (g i) r)

/-! Claims of validity, etc., and state identifications. -/

variable (x xh xj : Slide F E) {A : ℝ} {b : PairedAnnuli}
    {u : ∀ i, ℂ → GL (ax M E S i) ℂ}
    (P : b.Polished F (ax M E S) u A)
    (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))

local notation "o" => hallO F.C M
local notation "s" => hallO F.C S
local notation "L" => solo x A u p
local notation "R" => twin x xh xj A u p g

structure SoloLaw : Prop where
  valid : (L).Valid b
  exact : (L).Exact
  aimed (h : Accurate F (ax M E S) (fun i => (u i b.root).val) p) : (L).Aimed b
  turns (i z w) (d : Perm (M i))
    (h : pm ℂ (turn d) * u i z = u i w * pm ℂ (turn d)) :
    (L).Turns i z w (turn d) (fun _ => prodCongr d (.refl _))
  stable (h : b.Deck F M E S u 1) : (L).Stable b
  inp (r) : ((L).input r).x = Rect.operand o x.x s
  at_phase (θ) :
    valid.phase θ false = Rect.operand o x.x s ∧
    valid.phase θ true = run (P.phase θ) (Rect.operand o x.x s)
  tan : (L).dtan = tanShift p o x.x s

structure TwinLaw : Prop where
  valid : (R).Valid b
  exact : (R).Exact
  aimed (h : Accurate F (ax M E S) (fun i => (u i b.root).val) p) : (R).Aimed b
  turns (i z w) (d : Perm (M i)) (comm : Commute d (g i))
    (h : pm ℂ (turn d) * u i z = u i w * pm ℂ (turn d)) :
    (R).Turns i z w (translate d) (fun _ => prodCongr d (.refl _))
  stable (h : b.Deck F M E S u g) : (R).Stable b
  inp (r) : ((R).input r).x = Rect.input o x.x xh.x xj.x s r
  at_phase (θ r) :
    valid.phase θ r = Rect.output (P.phase θ) g o x.x xh.x xj.x s r
  tan : (R).dtan = tanDistance p g o x.x xh.x xj.x s

end Experiments
end Console

open Rect

class Slides : Prop extends OperatorBounds where
  step [Digit] {F : ThermalInput} (h : FlagTests.FlagTemplateLaws F.C)
      {W L H : Type} [Alphabet W] [Alphabet L] [Alphabet H]
      (n : ℕ) (e : W ≃ L × H) (u v : ℝ) :
    (Slide.step F n e u v).Fine
  solo {F : ThermalInput} {M E S : Safe F.C.mood}
      {A : ℝ} {b : PairedAnnuli} {u : ∀ i, ℂ → GL (ax M E S i) ℂ}
      (P : b.Polished F (ax M E S) u A)
      (p : ∀ i, Perm (ax M E S i))
      {x : Slide F E} (hx : x.Fine) :
    Console.SoloLaw x P p
  twin {F : ThermalInput} {M E S : Safe F.C.mood}
      {A : ℝ} {b : PairedAnnuli} {u : ∀ i, ℂ → GL (ax M E S i) ℂ}
      (P : b.Polished F (ax M E S) u A)
      (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))
      {x xh xj : Slide F E} (hx : x.Fine) (hh : xh.Fine) (hj : xj.Fine) :
    Console.TwinLaw x xh xj P p g
  moved_realizes {F : ThermalInput} {X Y : Safe F.C.mood} {p : Slide F X} (hp : p.Good) (g : X ⇝ Y) :
    (p.move g).x.val = (p.move g).rep.scroll.lat F.C
  operand_zero {F : ThermalInput} {X : Safe F.C.mood} {b : PairedAnnuli} {D : Console F X}
      (V : D.Valid b) (E : D.Exact) (r i z) (hz : z ∈ b.shell) :
    (F.C.wheel i).vol (D.operand r i z) = 0
  tendsto {F : ThermalInput} {X : Safe F.C.mood} {b : PairedAnnuli} {D : Console F X}
      (V : D.Valid b) (r : Bool) (θ : F.ι → Circle) (s : ℝ) :
    Tendsto (fun i => D.bill r i (b.phase (θ i)) s) F.b.U
      (𝓝 (call (V.phase θ r) (V.phase θ (!r)) s))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
