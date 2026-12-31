module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetAPI

/-!
# All bundles admit the required framings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

/-- Unframed definition of a bundle of rank ι on a sheeted cover:
a simultaneous frame torsor, lying over the sheet frames. -/
structure SheetFrames (P : Sheet D S) (ι : Type) [Fintype ι] [DecidableEq ι] where
  torsor : Torsor D (Cabin S ι)
  order {X : D.Test} (p : torsor.obj X) : C(X.base.space, Shuffle S)
  order_act {X : D.Test} (p : torsor.obj X) (g) (x) :
    order (torsor.act p g) x = order p x * (g x).perm
  order_res {X Y : D.Test} (f : X ⟶ Y) (p : torsor.obj Y) (x) :
    order (torsor.res f p) x = P.trans f x * order p (locMap f x)

namespace SheetFrames

/-- A presentation by framing on tests. -/
structure Frame (F : SheetFrames P ι) (B : SheetBundle P ι) where
  frame : F.torsor.Frame B.cabin
  aligned (X : D.Test) (x) : F.order (frame.val X) x = 1

variable {F : SheetFrames P ι} {B B' : SheetBundle P ι}

/-- All presentations of the same bundle differ by gauge. -/
def Frame.gauge (p : F.Frame B) (q : F.Frame B') : B.Gauge B' :=
  .ofCabin (p.frame.change q.frame) (fun X x => by
    have e := F.order_act (q.frame.val X)
      (F.torsor.coord (q.frame.val X) (p.frame.val X)) x
    rw [F.torsor.act_coord, p.aligned, q.aligned, one_mul] at e
    exact e.symm)


def Frame.pre (q : F.Frame B') (a : B.Gauge B') : F.Frame B where
  frame := q.frame.pre a.cabin
  aligned X x := by
    change F.order (F.torsor.act _ _) x = _
    rw [F.order_act, q.aligned, one_mul]; rfl

/-- Project an arbitrary testwise frame to sheet frames. -/
def ordering {L : TransLaw D (Cabin S ι)} (p : F.torsor.Frame L) :
    (L.push Cabin.permHom).Hom P where
  val X := F.order (p.val X)
  natural f x := by
    have e := F.order_res f (p.val _) x
    rw [p.natural, F.order_act] at e
    exact e

end SheetFrames

namespace SheetBundle

variable [IsSite D] (B : SheetBundle P ι)

/-- The standard frame torsor of a bundle in coordinates. -/
def frames : SheetFrames P ι where
  torsor := B.cabin.torsor
  order p := ⟨fun x => (p.down x).perm, Cabin.continuous_perm.comp p.down.continuous⟩
  order_act _ _ _ := rfl
  order_res _ _ _ := rfl

def frame : B.frames.Frame B where
  frame := B.cabin.frame
  aligned _ _ := rfl

end SheetBundle


namespace Universal

variable {L : TransLaw D G} [Finite S]

/-- Every bundle admits aligned frames, in fact a presentation from a sheet rep. -/
theorem bundle_object (u : Universal L) (F : SheetFrames (L.push σ) ι) :
    ∃ V : SheetRep σ ι, Nonempty (F.Frame (V.bundle L)) := by
  obtain ⟨φ,⟨p⟩⟩ := u.versal F.torsor
  let τ : Sheeting G S := Cabin.permHom.comp φ
  obtain ⟨c,⟨hc,he⟩,-⟩ := u.conjugator (φ := τ) (SheetFrames.ordering p)
  let b : Cabin S ι := .mk c 1
  let ψ : G →ₜ* Cabin S ι := {
    toFun g := b * φ g * b⁻¹
    map_one' := by simp
    map_mul' _ _ := by simp [mul_assoc]
    continuous_toFun := (continuous_const.mul φ.continuous).mul continuous_const }
  have perm g : (ψ g).perm = σ g :=
    (mul_inv_eq_iff_eq_mul).mpr (hc g)
  obtain ⟨V,eV,-⟩ := SheetRep.of_cabin ψ perm
  let a : (L.push V.cabin).Hom (L.push φ) := L.homConst b⁻¹ fun g => by
    rw [eV]
    change b⁻¹ * (b * _ * b⁻¹) = _
    rw [mul_assoc b, inv_mul_cancel_left]
  refine ⟨V,⟨⟨p.pre a, fun X x => ?_⟩⟩⟩
  change F.order (F.torsor.act (p.val X) _) x = _
  rw [F.order_act, show F.order (p.val X) x = c from he X x]
  exact mul_inv_cancel _


/-- Essential surjectivity on framed bundles. -/
theorem bundle_essSurj [IsSite D] (u : Universal L) (B : SheetBundle (L.push σ) ι) :
    ∃ V : SheetRep σ ι, Nonempty ((V.bundle L).Gauge B) := by
  obtain ⟨V,⟨p⟩⟩ := u.bundle_object B.frames
  exact ⟨V,⟨p.gauge B.frame⟩⟩

end Universal

namespace SheetFrames

/-- Transport unframed definition from one ordering to another, by composing
the projection to sheet frames. -/
def reorder (F : SheetFrames P ι) {P' : Sheet D S} (a : P.Hom P') : SheetFrames P' ι where
  torsor := F.torsor
  order {X} p := a.val X * F.order p
  order_act _ _ _ := by simp [F.order_act, mul_assoc]
  order_res _ _ _ := by simp [F.order_res, ← mul_assoc, a.natural]

theorem Frame.send_order {F F' : SheetFrames P ι} {B : SheetBundle P ι}
    (p : F.Frame B) (q : F'.Frame B) (v : F.torsor.obj X) :
    F'.order ((p.frame.send q.frame).app v) = F.order v := by
  apply ContinuousMap.ext
  intro x
  have e := F.order_act (p.frame.val X) (F.torsor.coord (p.frame.val X) v) x
  rw [F.torsor.act_coord, p.aligned] at e
  change F'.order (F'.torsor.act (q.frame.val X) _) x = _
  rw [F'.order_act, q.aligned]
  exact e.symm

end SheetFrames


/-- On a connected sheet a locally constant rank function is constant. -/
theorem SheetConnected.rank (c : SheetConnected P)
    (test : ∃ X : D.Test, Nonempty X.base.space)
    (a : SheetMap P (TransLaw.trivial D (Shuffle ℕ))) :
    ∃ n, ∀ X x s, a.val X x s = n := by
  obtain ⟨s⟩ := c.1
  obtain ⟨A,⟨p⟩⟩ := test
  let n := a.val A p s
  let b : SheetMap (TransLaw.trivial D (Shuffle ℕ)) (TransLaw.trivial D (Shuffle Bool)) := {
    val _ _ m := decide (m = n)
    locally _ := .const _
    natural _ _ _ := rfl }
  obtain ⟨i,hi⟩ := c.2 (b.comp a)
  have h : i = true := (hi A p s).symm.trans (decide_eq_true rfl)
  exact ⟨n, fun X x t => of_decide_eq_true ((hi X x t).trans h)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
