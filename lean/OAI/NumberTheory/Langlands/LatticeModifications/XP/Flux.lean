module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.XPWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Paid wheel: any axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Probe _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p}
  {σ : Type} {f : σ → Fee} {A : σ → Forge (x.machine m)}

/-- Entry dialed at specified fees. -/
abbrev dial (f : σ → Fee) : σ → ℚ →+ Entry I ℚ :=
  fun j => (f j).pace

lemma pace_zero (w : Qty) : pace (I := I) w 0 = w.path := by
  ext <;> simp [pace,Qty.path]

abbrev paid [Finite σ] (f : σ → Fee) (z : Forge.Wheel A) (c : Stamp (x.machine m)) :
    Abacus (x.machine m) ℚ (Line ℚ (Forge.dims A)) :=
  ⟨c,z.ruler (dial f)⟩

namespace Torches

lemma stencil_eq : (t.decree U F a m).stencil 0 (dial f) = Fee.stencil F f := by
  unfold Edict.stencil Fee.stencil
  have h : (t.decree U F a m).head.lab (I := I) 0 = 0 := by
    ext (_|_) <;> rfl
  rw [h]
  apply congrArg
  exact funext fun _ => Fee.lab _

def Paid (t : Torches x p) (U : UFrame I) (F : Face) (a : ℚ) (f : σ → Fee)
    (z : Forge.Wheel A) :=
  z.Ok (t.decree U F a m) (dial f)

variable {z : Forge.Wheel A}

lemma Backed.basic (g : t.Backed U F a m b s) : (t.decree U F a m).Basic :=
  g.choose_spec.basic

lemma Paid.calibrated [Forge.DialLaw] [Finite σ]
    (h : t.Paid U F a f z) (g : t.Backed U F a m b s) :
    (z.ruler (dial f)).Calibrated (t.decree U F a m) (Fee.stencil F f) := by
  have j := Forge.DialLaw.calibrated h g.basic
  rwa [stencil_eq] at j

variable [Serre.Available.{0}]

lemma Backed.placed {P : Type} [SmallCategory P] {u r}
    (g : t.Backed U F a m b s)
    (h : x.AtMark U m F r u)
    {l : Ruler (x.machine m) ℚ P}
    (hl : l.Accepts (t.decree U F a m)) :
    (Abacus.mk u l).Placed (t.bill U F a m) r (.id _) where
  pos := h.pos
  scaled := h.scaled
  packet i := by
    have ol : (t.decree U F a m).loom.OK _ := hl i
    exact h.fits g.choose_spec.age ol.usage
  seed v := by
    change u.Fits _ (Batch.word v.1.val.w v.1.val.aux)
    apply h.fits g.choose_spec.age
    rw [Batch.use_word]
    exact v.1.property.usage

lemma Paid.valid_at [Forge.DialLaw] [Finite σ] {c r}
    (h : t.Paid U F a f z) (g : t.Backed U F a m b s) (hk : x.AtMark U m F r c) :
    (paid f z c).Valid (t.bill U F a m) (Fee.stencil F f) r (.id _) :=
  let e := h.calibrated g
  ⟨g.placed hk e.accepts,e⟩

lemma Paid.valid [Forge.DialLaw] [Finite σ]
    (h : t.Paid U F a f z) (g : t.Backed U F a m b s) :
    (paid f z (x.scenery.stamp m F)).Valid (t.bill U F a m) (Fee.stencil F f) 1 (.id _) :=
  h.valid_at g g.choose_spec.age.atMark

abbrev Wheel (t : Torches x p) (F : Face) (m : T.Records) (s : ℕ → ℕ) (f : σ → Fee) :=
  Forge.Wheel (t.works F m s ∘ f)

omit [Serre.Available.{0}] in
lemma Backed.make [Countable σ] (g : t.Backed U F a m b s)
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (live : ∀ i, (f i).Live F a) :
    ∃ z : t.Wheel F m s f, t.Paid U F a f z :=
  (g.choose_spec.factory peer live).wheel g.basic

lemma Backed.wheel [Service] [Countable σ] (g : t.Backed U F a m b s)
    (live : ∀ i, (f i).Live F a) :
    ∃ z : t.Wheel F m s f, t.Paid U F a f z :=
  g.make g.life.peer live

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
