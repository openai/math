module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Verdict
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word

/-!
# Geometry of trials

View as Pressure words for evaluating RR on actual models.
In a crossing-shaped slot with only one color-side in use, view as word
in that single chamber. We aim for RR evaluated on the degree
model of that resulting word.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply PressureRoots
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {k : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Spatial data precisely match: same named flags, tags and clocks,
same actual order on each chip. -/
structure Frontispiece (t : Terrain k y) (A : Badges) (w : Word k) : Prop where
  chips : w.a = A
  x : w.x = Badge.chip
  sched : w.s = t.sched
  step (z) : (w.shape z).step = (y z).step
  tag : w.v.tag = t.venue.tag
  full : ∀ z ∈ w.a.slots, ¬ (w.shape z).Ordinary →
    ∀ side, ∃ b ∈ w.a, b.slot = z ∧ w.s.side b.col = side
  orders (b) : b ∈ A →
    (w.shape b.slot).order (t.side b.col) = (y b.slot).order (t.side b.col)

namespace Frontispiece

variable (t : Terrain k y) (A : Badges)

/-- In each slot, chamber-side assignment. -/
private structure Covers (r : ℕ → Bool → Bool) : Prop where
  full (z) : (∀ s, ∃ b ∈ A, b.slot = z ∧ t.side b.col = s) ∨ r z false = r z true
  id (z) : (∀ s, r z s = s) ∨ r z false = r z true
  loyal (b) : b ∈ A → r b.slot (t.side b.col) = t.side b.col

private lemma covers : ∃ r, Covers t A r := by
  classical
  let P z s := ∃ b ∈ A, b.slot = z ∧ t.side b.col = s
  let r z s := if P z false then if P z true then s else false else true
  refine ⟨r, ?_, ?_, ?_⟩
  · intro z
    unfold r
    split
    · split
      · left; exact fun | false => by assumption | true => by assumption
      · right; rfl
    · right; rfl
  · intro z
    by_cases h : P z false
    · by_cases g : P z true
      · exact Or.inl (fun _ => by simp [r, h, g])
      · exact Or.inr (by simp [r, h, g])
    · exact Or.inr (by simp [r, h])
  · intro b hb
    have hs : P b.slot (t.side b.col) := ⟨_, hb, rfl, rfl⟩
    generalize t.side b.col = s at hs ⊢
    cases s <;> simp [r, hs]

private def chamber (q : S.QuakeShape) (r : Bool → Bool) : S.QuakeShape :=
  { q with order := q.order ∘ r, nodup := fun s => q.nodup (r s), mem := fun s => q.mem (r s) }

variable {t A}
variable {I : Type} {L : Loupe I} {f : Face}

lemma available (c : L.Calibrated f) (sub : A ⊆ L.pool) (ne : A.Nonempty)
    (fit : Terrain.Fits f t) :
    ∃ w, Frontispiece t A w := by
  have o := c.on sub
  obtain ⟨r, h⟩ := covers t A
  refine ⟨{ a := A, shape := fun z => chamber (y z) (r z),
            x := Badge.chip, s := t.sched, v := ⟨t.venue.tag⟩,

            nonempty := ne, strict := ?_, gallery := ?_ },
          rfl, rfl, rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · intro b hb
    change S.clock.Strict ((y b.slot).order (r b.slot (t.side b.col))) _ ∧ _
    rw [h.loyal b hb]
    exact fit.legal.chamber _ (o.col hb)
  · intro z hz
    refine ⟨fun s => (fit.legal.legal z (o.slots hz)).neutral (r z s),
      fit.legal.standard z (o.slots hz), ?_⟩
    rcases h.id z with e|e
    · change FieldSetup.Scope.Quake.Divided (l := k) ⟨chamber (y z) (r z), t.venue.tag z⟩
      rw [show r z = _ from funext e]
      exact fit.dividedQ z (o.slots hz)
    · exact Or.inl (congrArg (y z).order e)
  · intro z _ hord
    exact (h.full z).resolve_right fun e => hord (congrArg (y z).order e)
  · exact fun b hb => congrArg (y b.slot).order (h.loyal b hb)

end Frontispiece

namespace Verdict

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p}
variable {L : Loupe I} {f : Face} {T : I → Terrain l y} {t : Terrain l y} {A : Badges}
variable {cut : ∀ i, o.Cuts S (L.letters A i)}
variable (h : Verdict L f T t A cut)
include h

lemma frontispiece : ∃ w, Frontispiece t A w :=
  Frontispiece.available h.calibrated h.sub h.nonempty h.fits

lemma current (fits : ∀ᶠ i in L.f, Terrain.Fits f (T i)) :
    ∀ᶠ i in L.f, ∃ w, Frontispiece (T i) A w :=
  fits.mono (fun _ => Frontispiece.available h.calibrated h.sub h.nonempty)

end Verdict
end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
