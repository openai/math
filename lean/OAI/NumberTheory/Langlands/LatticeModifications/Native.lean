module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Scalar
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH
public import OAI.AlgebraicGeometry.Langlands.DimDefs

/-!
# Admissibility by weak superharmonic majorants

Interface for scalar escape (and the corresponding `EscapeAPI`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Tags.String Gale MGL AlgebraicGeometry.Langlands.Berk
open scoped AlgebraicGeometry.Langlands.Berk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

namespace Rig

open AlgebraicGeometry.Langlands

abbrev scene (a : l.Rig) (z) := (a.cue z).scene a.side a.neutral

variable {a : l.Rig} {z : S.Timbre p}

/-- Approximate superharmonic majorant touching at a prescribed point. -/
def Majorant (X : Sheet p) (f : X.Pt → ℝ) (t : X.Pt) (err : ℝ) : Prop :=
  IsCurve X.A →
  ∀ ε > (0 : ℝ), ∃ v : X.Pt → ℝ, Berk.WPSHOn {x : Berk X.A | Covered (K p) x} (-v) ∧
    (∀ s, f s - err ≤ v s) ∧ v t ≤ f t + err + ε

structure Tests (u : a.U z) (k : ℕ) (r C : ℝ) : Prop where
  lower (d : AutoSpace S.n F) (hd : d ∈ levels S k) :
    ∃ b, ∀ x : a.String z, x.Bounded k → b ≤ u d x
  shift (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    u (l.view d (1,j,1)) ((a.cue z).shift j⁻¹ x) = u d x
  arc (d : AutoSpace S.n F) (hd : d ∈ levels S k)
    (X : Sheet p) (g : (a.scene z).Path X.A)
    (b : ℝ) (hr : b ≤ r) (hg : g.Harbor b k) (hsz : g.tune.Size b)
    (hx : ∀ s, (g.strings s ()).Bounded k)
    (t : X.Pt) (ht : (g.evalTune t).Size 0) :
    Majorant X (fun s => u d (g.strings s ())) t (C*b)

def native (a : l.Rig) : a.Admissibility := ⟨Tests⟩

abbrev Tested (u : a.U z) (k : ℕ) (C : ℝ) := Good a.native u k C

variable (a)

def BassLaw (E : ℕ → ℕ) : Prop :=
  ∀ {z C} (_hC : 0 ≤ C) (k : ℕ) (u : a.U z), Tested u (E k) C →
    ∀ d ∈ levels S k, ∀ x y : a.String z, x.Bounded k → y.Bounded k →
      (x.lat (Fin.last _)).red.degreeAt = (y.lat (Fin.last _)).red.degreeAt →
      bass u d x = bass u d y

structure North (E : ℕ → ℕ) : Prop where
  bassLaw : a.BassLaw E

  anchor {C} (hC : 0 ≤ C) : ∃ L > 0, ∀ {z} (k : ℕ) (u : a.U z),
    Tested u (E k) C → ∀ d ∈ levels S k, ∀ x : a.String z, x.Bounded k →
      ∀ t > 0, Low u d x (E k) (a.center z) t L

  test {C price} (hC : 0 ≤ C) (hp : 0 < price) (h : ℝ) (hh : 0 < h) :
    ∃ t > 0, ∃ list, Stencil a.native E C price t h (Clear (4*h)) list

structure Full (E : ℕ → ℕ) : Prop extends Escape a.native E where
  bassLaw : a.BassLaw E

end Rig

class EscapeAPI (l : S.Scope p) : Prop where
  escape (hs : S.Strong p) (a : l.Rig) : ∃ E, (∀ k, k ≤ E k) ∧ a.Full E

namespace Rig

variable {a : l.Rig} {z : S.Timbre p} {u : a.U z} {k m : ℕ} {r C : ℝ}
    {d e : AutoSpace S.n F} {x y : a.String z}

lemma Tests.weaken (h : Tests u k r C) (hle : m ≤ k) : Tests u m r C where
  lower d hd := (h.lower d ((levels S).subset hle hd)).imp fun _ hb x hx =>
    hb x (hx.weaken (by exact_mod_cast hle))
  shift := h.shift
  arc d hd X g b hr hg hsz hx t ht :=
    h.arc d ((levels S).subset hle hd) X g b hr (hg.mono le_rfl hle) hsz
      (fun s => (hx s).weaken (by exact_mod_cast hle)) t ht

lemma Tested.weaken (h : Tested u k C) (hle : m ≤ k) : Tested u m C := by
  obtain ⟨r,hr,hu⟩ := h
  exact ⟨r,hr,Tests.weaken hu hle⟩

lemma Relabel.weaken (h : Relabel u d x k e) (hle : k ≤ m) : Relabel u d x m e :=
  ⟨(levels S).subset hle h.tier, h.via, h.bass_le, h.bass_eq⟩

lemma Low.weaken {t price} (h : Low u d x k y t price) (hle : k ≤ m) :
    Low u d x m y t price :=
  h.imp fun _ he => ⟨he.1.weaken hle, he.2⟩

variable {E E' : ℕ → ℕ}

lemma Stencil.weaken {price t h P list}
    (hs : Stencil a.native E C price t h P list) (hle : E ≤ E') :
    Stencil a.native E' C price t h P list where
  finite := hs.finite
  near := hs.near
  low hz k u hu d hd x hx :=
    (hs.low hz k u (Tested.weaken hu (hle k)) d hd x hx).imp fun _ hc =>
      ⟨hc.1, hc.2.weaken (hle k)⟩

lemma BassLaw.weaken (hb : a.BassLaw E) (hle : E ≤ E') : a.BassLaw E' :=
  fun hC k u hu => hb hC k u (hu.weaken (hle k))

lemma North.weaken (h : a.North E) (hle : E ≤ E') : a.North E' where
  bassLaw := BassLaw.weaken h.bassLaw hle
  anchor hC :=
    (h.anchor hC).imp fun _ hh => ⟨hh.1, fun k u hu d hd x hx t ht =>
      (hh.2 k u (hu.weaken (hle k)) d hd x hx t ht).weaken (hle k)⟩
  test hC hp r hr := (h.test hC hp r hr).imp fun _ hh =>
    ⟨hh.1, hh.2.imp fun _ hs => hs.weaken hle⟩

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open Tags.String

variable {G : Ground} (F : FieldOver G) {Q : Profile G.n G.E}
    {z w : Q.Panel → Tag G.p F.K}
    {x : (Tags.ofTag Q G.σ z).String} {y : (Tags.ofTag Q G.σ w).String}

lemma linkBox_shift {d} (j : G.J) :
    LinkBox d (F.shift z j x) (F.shift w j y) ↔ LinkBox d x y := by
  have aux (j : G.J) {x : (Tags.ofTag Q G.σ z).String} {y : (Tags.ofTag Q G.σ w).String}
      (h : LinkBox d x y) : LinkBox d (F.shift z j x) (F.shift w j y) :=
    ⟨fun i => (h.lat i).smul (Gauge.Congr.refl ..), h.aux⟩
  refine ⟨fun h => ?_, aux j⟩
  simpa only [← F.shift_mul,inv_mul_cancel,F.shift_one] using aux j⁻¹ h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) {s : Bool} {x y : q.String s}

lemma synch_shift {t} (j : l.J) :
    Synch t (q.shift j x) (q.shift j y) ↔ Synch t x y :=
  l.field.linkBox_shift j
