module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater.Punching
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.VoiceCap

/-!
# Calibrating the score and charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

variable {o : h.Staff} {T : X.Tickets b h.Seat}

open Fare Theater
variable {W : Directory o d} {t : d.Turn} {q : Charge Z}

def readout (t : d.Turn) (c : Cast Z) (T : X.Tickets b h.Seat) (w : h.Wave) :
    X.Vox b :=
  fun i => dunk (v.width i * t.slide) (w.batch c T i)

variable (s : Headliner d c o T) (M : Prints W t c q)
include s

lemma lift : (t.piece b X N c).Lift d.Q.ε q.s (readout t c T M.run) :=
  s.fire.lift t s.site q.nonneg M.lit M.playing (Eventually.of_forall fun _ => rfl)

lemma dock (k) :
    (t.piece b X N c).Dock (q.next k) (readout t c T (M.strike k)) :=
  s.fire.dock t s.site (next_nonneg q _) (M.strike_lit k)
    (Eventually.of_forall fun _ => rfl)

lemma cap :
    ∀ᶠ i in U.f, ∀ x,
      (punch q (M.run.notes i x)).cap
          (T i x (c.tint (M.run.starts i x)) ∘ c.tint) ≤
        X.premium b d i * M.bill i x := by
  filter_upwards [s.fire.vote, M.punchable] with i vote valid
  intro x
  have h := (vote x).voiceBill c.embed (c.tint (M.run.starts i x)) 0
    (valid x)
    ((face_pos X b d.ap _ _).le) s.dress.casts.mem
  have pitch : Theater.chord o i x ∘ c.embed =
      fun k => pitches o c k i (x k) :=
    funext fun k => Theater.chord_lead _ c _ _ _
  rw [pitch, s.face, mul_assoc,
    show M.run.starts i x = q.s - M.run.notes i x from rfl, punches] at h
  exact h

lemma due :
    ∀ᶠ i in U.f,
      drop (readout t c T M.run i)
          (Finset.univ.sup fun k => readout t c T (M.strike k) i) ≤
        X.premium b d i * ∑ x ∈ M.run.seats i, M.bill i x := by
  filter_upwards [s.cap M] with i hi
  rw [Finset.mul_sum]
  refine le_trans
    (drop_sum_cap (M.run.seats i) (fun x => punch q (M.run.notes i x))
      (fun x => T i x (c.tint (M.run.starts i x)) ∘ c.tint)
      (v.width i*t.slide)
      (Finset.univ.sup fun k => readout t c T (M.strike k) i) ?_)
    (Finset.sum_le_sum fun x _ => hi x)
  intro x hx k _
  refine le_trans ?_ (Finset.le_sup
    (f := fun k => readout t c T (M.strike k) i) (Finset.mem_univ k))
  rw [call]
  exact Mor.push_mono _ (Finset.le_sup
    (f := (M.strike k).grad c T i)
    (show x ∈ (M.strike k).seats i from hx))

omit [GenericKit] [VelocityKit] [Serre.Available] s in
private lemma receipt {x y a p m n e : ℝ}
    (hx : 0 < x) (hp : 0 < p) (hn : 0 ≤ n)
    (allow : x*a ≤ y*e)
    (budget : m ≤ (a*p)*n) :
    x*m ≤ (y*p)*(e*n) := calc
  _ ≤ x*((a*p)*n) := mul_le_mul_of_nonneg_left budget hx.le
  _ = (x*a)*(p*n) := by ring
  _ ≤ (y*e)*(p*n) := mul_le_mul_of_nonneg_right allow (mul_nonneg hp.le hn)
  _ = _ := by ring

lemma calibrated (t : d.Turn) (W : Directory o d) :
    (t.piece b X N c).Cal (Fintype.card (Ax S)) d.Q.toDrill (h.grain d) (W.scale c) := by
  intro q hq
  obtain ⟨M⟩ := prints W t s.admitted s.compact hq
  refine ⟨readout t c T M.run, fun k => readout t c T (M.strike k),
    s.lift M, s.dock M, ?_⟩
  filter_upwards [s.due M, M.budget, s.allowance s.par _ le_rfl]
    with i due budget allow
  rw [t.portion_eq s.admitted, ← Finset.mul_sum]
  exact le_trans due
    (receipt (premium_pos _) (portion_pos W.lead s.admitted t i)
      (Finset.sum_nonneg fun _ _ => Fare.rate_nonneg ..) allow budget)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner
