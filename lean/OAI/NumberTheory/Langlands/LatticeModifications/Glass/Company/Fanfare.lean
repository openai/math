module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Adagio
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Sprint

/-!
# Parent tiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company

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

open Theater Singer Headliner
variable {n : Type} {tr : Troupe r U n}

variable {co : Company tr Z} {o : h.Staff} {T : tr.parent.Tickets b h.Seat}

def tag (co : Company tr Z)
    (T : tr.parent.Tickets b h.Seat) (W : Directory o d) :
    (d.ensemble b tr.parent N).TagsAt W.roll.L (n × Z) :=
  fun i x q => T i (W.seat i x) (d.startTint co.lead) (co.united d q)

lemma lands (s : Headliner d co.lead o T) (lead : h.leads = co.lead)
    (W : Directory o d) :
    (d.ensemble b tr.parent N).Dock 0
      (fun i => Finset.univ.sup fun x => co.tag T W i x 0) := by
  have lit := W.lit lead
  rw [show co.lead.tint 0 = 0 from voice_zero _] at lit
  apply s.fire.ends s.site lit
  refine Eventually.of_forall fun i => ?_
  simp only [tag, co.united_zero]
  exact rapid_sum T W co.lead i

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma notes (co : Company tr Z) (W : Directory o d) (i x) :
    Theater.chord o i (W.seat i x) ∘ co.rows =
      voices (fun j => W.scale (co.slow j)) i x :=
  funext fun jk => W.chord (co.slow jk.1) i x jk.2

lemma chorus [Fintype n] (s : Headliner d co.lead o T)
    (lead : h.leads = co.lead) (W : Directory o d)
    {coin} (ok : Par U (tr.parent.buck b) coin) :
    (d.ensemble b tr.parent N).Chorus (d.tempo v) d.Q coin (W.scale co.lead)
      (fun j => W.scale (co.slow j)) (co.tag T W) where
  lands := lands s lead W
  tiles := {
    valid := by
      filter_upwards [s.fire.vote] with i vote
      intro x
      refine ⟨fun _ _ h => (vote (W.seat i x)).anti _ (co.united_mono h), ?_⟩
      intro q
      rw [Day.total_tempo]
      exact (vote (W.seat i x)).killed (d.startTint co.lead) (co.united d q)
    cap B hb := by
      filter_upwards [s.fire.vote, s.covers ok] with i vote cover
      intro x
      rw [mul_assoc (1+_), ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right cover
        (mul_nonneg (swell_nonneg ..) (bill_nonneg hb _)))
      have cap := (vote (W.seat i x)).voiceSpare co.rows (d.startTint co.lead)
        (d.noteTint co.lead) hb ((face_pos _ _ d.ap _ _).le)
        co.rows_mem (r := co.lead.embed) (s.dress.casts.mem) co.spare
      have gap (k) : d.noteTint co.lead (co.lead.embed k) = d.Q.G :=
        voice_apply _ _ _ k
      rw [co.notes] at cap
      simp only [gap] at cap
      rw [W.swell_eq, mul_assoc (decay _), ← mul_assoc, ← s.face]
      exact cap
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company
