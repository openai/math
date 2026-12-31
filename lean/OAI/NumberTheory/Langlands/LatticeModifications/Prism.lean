module

public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn

/-!
# Changing zoom instructions off the active badges

Convenience for word enlargement: set all these zooms to that of
the record holder. Daisy unchanged on the original word.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {A : Badges} {z z' : I → Badge → ℕ}

namespace Terrain

def Aligned (A : Badges) (z z' : I → Badge → ℕ) : Prop :=
  ∀ i b, b ∈ A → z i b = z' i b

/-- Extras use zoom of the record. -/
def Normalized (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) : Prop :=
  ∃ a, Fastest U z A a ∧ ∀ i b, b ∉ A → z i b = z i a

namespace Aligned

variable (e : Aligned A z z')
include e

lemma symm : Aligned A z' z :=
  fun _ _ ha => (e _ _ ha).symm

lemma micro {a} (ha : a ∈ A) :
    (fun i => (lens (z i)).micro a) = (fun i => (lens (z' i)).micro a) :=
  funext fun i => congrArg zoomMicro (e i a ha)

lemma flight (h : Flight U A Badge.chip (fun i => (lens (z i)).micro)) :
    Flight U A Badge.chip (fun i => (lens (z' i)).micro) := by
  have big : ∀ a ∈ A, BigMicro U (fun i => (lens (z' i)).micro a) :=
    fun a ha => by simpa only [micro e ha] using h.big a ha
  refine ⟨big,?_,.canonical big (fun _ _ => rfl)⟩
  intro a ha b hb hs ne
  simpa only [micro e ha,micro e hb] using h.compare a ha b hb hs ne

lemma fastest {a} (h : Fastest U z A a) : Fastest U z' A a :=
  ⟨h.1,fun b hb n => by simpa only [micro e h.1,micro e hb] using h.2 b hb n⟩

lemma morn {D : Daylight S} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {j} {t : Terrain l y} {T} {f : Fleck _ j} {a} (h : D.Morn U T t z A f a) :
    D.Morn U T t z' A f a :=
  { h with flight := flight e h.flight }

end Aligned

lemma normalize {j} (h : Flight U A Badge.chip (fun i => (lens (z i)).micro)) (s : A.slots = {j}) :
    ∃ z', Aligned A z z' ∧ Normalized U z' A := by
  obtain ⟨a,ha⟩ := h.fastest (show j ∈ A.slots by simp [s])
  have : A.atSlot j = A := by
    ext b
    refine Badges.mem_atSlot.trans (and_iff_left_of_imp fun hb => ?_)
    have t : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    simpa only [s,Finset.mem_singleton] using t
  rw [this] at ha
  let z' i b := if b ∈ A then z i b else z i a
  have e : Aligned A z z' := fun i b hb => by simp [z',hb]
  exact ⟨_,e,a,e.fastest ha,fun i b nb => by simp [z', nb]⟩

end Terrain

variable {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

namespace Terrain

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (T : I → Terrain l y)

/-- Capsule depends on terrain and final sigil word; not on zoom presentation. -/
def rawCap (Z : Finset ℕ) (w : I → Sigils) : Capsule (fun _ => o.C)
    (fun i => (T i).venue.Pose Z) where
  bundle i := o.bundle S (w i)
  cut i := o.vox.rect (T i) (w i)
  mass i := (w i).mass
  unit i := (T i).unit B.gears (w i)
  mass_pos _ := Sigils.mass_pos _
  unit_pos _ := Terrain.unit_pos ..

lemma cap_eq (t : Terrain l y) :
    (cap o T t z A : Capsule _ (fun i => (T i).venue.Pose A.slots)) =
    rawCap o T A.slots (fun i => A.withZoom (z i)) := by
  let c := cap o T t z A
  change Capsule.mk _ _ c.mass c.unit _ _ = _
  unfold rawCap
  congr 1
  · exact funext (prize_mass o T t z A)
  · exact funext (prize_unit o T t z A)

omit [GenericKit] [VelocityKit] in
lemma Aligned.word (e : Aligned A z z') :
    (fun i => A.withZoom (z i)) = fun i => A.withZoom (z' i) :=
  funext fun i => Badges.withZoom_congr (e i)

lemma Aligned.cap (t : Terrain l y) (e : Aligned A z z') :
    (cap o T t z A : Capsule _ (fun i => (T i).venue.Pose A.slots)) =
    cap o T t z' A := by
  rw [cap_eq,cap_eq,e.word]

omit [VelocityKit] in
lemma Aligned.spot (t : Terrain l y) (e : Aligned A z z') {j} (f : Fleck _ j) :
    ((land T t z).spot A f : ∀ i, ℝ → Set ((T i).venue.Pose A.slots)) =
      (land T t z').spot A f := by
  funext i u
  ext a
  refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => ?_
  have : (land T t z).micro i b = (land T t z').micro i b := congrFun (e.micro hb) i
  rw [this]
  rfl

def Victorious [Serre.Available.{0}] (U : UFrame I) (t : Terrain l y)
    (z : I → Badge → ℕ) (A : Badges) {j} (f : Fleck (fun i => (T i).venue) j) (u : ℝ) : Prop :=
  ∃ hc : (cap o T t z A).Valid U, (lease o T t z A f).Triumph hc u

lemma Aligned.victorious [Serre.Available.{0}] (t : Terrain l y)
    {j} (f : Fleck (fun i => (T i).venue) j) (u : ℝ) (e : Aligned A z z') :
    Victorious o T U t z A f u = Victorious o T U t z' A f u := by
  let P (c : Capsule (fun _ => o.C) (fun i => (T i).venue.Pose A.slots)) (area) :=
    ∃ hc : c.Valid U, Lease.Triumph ⟨area,(lease o T t z A f).r⟩ hc u
  exact congrArg₂ P (e.cap o T t) (e.spot o T t f)

end Terrain

namespace Notary.Claim

variable {T : I → WireSys B.N}

def witnessSession (p : Claim S T) (A : Badges) (w : I → Sigils) :
    Seek.Session S T w where
  o := p.o
  l := p.l
  y := p.y
  yaw := p.u
  price u := p.limit.sched.sigma A * p.fleck.blot.rent u
  task i := ⟨p.run i,fun j => waxRecord p.o (p.run.site ⟨i,j⟩) p.fleck.blot
    (p.fleck.center ⟨i,j⟩) (w i)⟩

lemma session_eq (p : Claim S T) :
    p.session z A = p.witnessSession A (fun i => A.withZoom (z i)) := by
  unfold session Mission.Run.session witnessSession
  congr 1
  funext i
  dsimp only
  congr 1
  funext j
  exact Terrain.annuity_eq ..

lemma Daisy.zoom [Serre.Available.{0}] {p q : Claim S T}
    (d : Daisy U z A p q) (e : Aligned A z z') : Daisy U z' A p q where
  triumph := by
    change Victorious _ _ _ _ _ _ _ _
    have e' : Aligned A (p.run.zoom z) (p.run.zoom z') := fun i => e i.1
    exact (e'.victorious ..).mp d.triumph
  leads := by
    have h := d.leads
    unfold Leads at h ⊢
    rw [session_eq,session_eq] at h ⊢
    rw [← e.word]
    exact h

end Notary.Claim
end OAI.NumberTheory.Langlands.LatticeModifications
