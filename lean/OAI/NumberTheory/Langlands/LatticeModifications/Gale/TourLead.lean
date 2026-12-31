module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSpiral
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Song.TourCourse
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.HorizonRead

/-!
# Main course

Load the spiral route and apply jump identity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup Real Digit Fr
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p}
  {W : World} {r A : ℝ}

abbrev legCount (S : FieldSetup F) := Fintype.card S.Leg

namespace Song

variable (s : Song l) (m : ℕ)

def Proper (W : World) (m : ℕ) :=
  ∃ (σ : Type) (c : s.Course σ), c.Runs (drum p m (legCount S) W.N) W

def Soft (W : World) (m : ℕ) (A : ℝ) :=
  0 ≤ A ∧ (∀ w, |(s.slab w).mass| ≤ A) ∧
  ((legCount S : ℝ) * 2 + 1) * (A * (2 * shrink p m * ((legCount S : ℝ) * S.n))) ≤ W.err / 2

abbrev lead : Song l := { s with b := none }

namespace Lead
open _root_.OAI.NumberTheory.Langlands.Witt

def back (l : S.Scope p) : Move p S.n S.Emb := Move.shift l.perm.symm (-1)

lemma rate : (back l).rate = (p.val : ℝ)⁻¹ := by
  change (p.val : ℝ) ^ (-1 : ℤ) = _
  rw [zpow_neg, zpow_one]

lemma wrap (x : Lat p S.n S.Emb) :
    (back l).lat ((s.q.tags s.side).twist x) = x := by
  obtain ⟨g, rfl⟩ := Coset.mk_surjective x
  rw [Tags.twist_mk]
  change Coset.mk _ (Gauge.shiftMap l.perm.symm (Frame.frob ^ (-1 : ℤ)).toRingHom
    (Gauge.shiftMap l.perm Frame.frob.toRingHom g)) = _
  rw [← Gauge.shiftMap_comp_apply, Equiv.self_trans_symm, zpow_neg, zpow_one]
  let f : (FrameC p) ≃+* _ := Frame.frob
  have e : f⁻¹.toRingHom.comp f.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => f.symm_apply_apply x
  rw [e]
  simp

abbrev reads (w : s.lead.Index) := s.profile.reading w

def course : s.lead.Course s.profile.Leg where
  code w := Spiral.code (back l) m (reads s w)
  load x := ⟨fun i => x.face (.inl i), x.tails⟩
  dest _ x := let d := Spiral.dest (back l) m x.dest; Spiral.pair d d

variable {s}
lemma home (w : s.lead.Index) (x : s.Site) :
    s.lead.home w x =
      Spiral.pair (x.string.lat (reads s w).1) (x.string.lat (reads s w).2) := by
  have h : s.q.Presents x.plate x.string := s.q.presents_plate _ _
  ext i : 1
  change Bool at i
  cases i
  · exact h.vertex _
  · change _ = Coset.coDual (x.string.lat _)
    rw [← h.vertex, Coset.coDual_mk]
    rfl

lemma chain {x : Card s.lead} (hx : x.Legal W) :
    Spiral.Chain (back l) ((course s m).load x) x.site.string.lat x.dest where
  src _ := rfl
  dst _ := rfl
  wrap := by rw [x.site.string.start]; exact wrap _ _
  trail := hx.dest

variable (s)

/-- Input voltages per leg recover dual of ideal bill. -/
def Matches (ξ : S.clock.Panel → ℝ) (φ : s.profile.Leg → ℝ) :=
  ∀ i, φ i = ξ (.inl (s.arr.legEquiv i))

lemma matches_card (x : Card s.lead) :
    Matches s x.volt ((course s m).load x).value := by
  intro i
  change _ = (x.face (s.arr.panelEquiv.symm (s.arr.panelEquiv (.inl i)))).volt
  rw [Equiv.symm_apply_apply]
  rfl

variable {s} {ξ : S.clock.Panel → ℝ} {φ : s.profile.Leg → ℝ}

lemma Matches.bill (h : Matches s ξ φ) (hd : s.Ready) :
    ∑ w : s.lead.Index, (s.lead.slab w).mass *
        (Spiral.ideal p φ (reads s w).1 + Spiral.ideal p φ (reads s w).2) =
    s.lead.bill ξ := by
  have Δ (i : s.profile.Leg) :
      Spiral.ideal p φ i.succ - Spiral.ideal p φ i.castSucc =
      -ξ (.inl (s.arr.legEquiv i)) := by rw [Spiral.ideal_step, h]
  refine (s.q.shape.jump_main (p := p) hd (Spiral.ideal p φ) (Spiral.ideal p φ)
    (fun i => -ξ (.inl i)) Δ Δ ?_).trans ?_
  · rw [Spiral.ideal_zero, Spiral.ideal_end, smul_eq_mul, mul_add]
  · simp [Song.bill, voice, ClockData.vote, ClockData.reads, Fintype.sum_sum_type]

variable (s)

lemma length : s.profile.word.length = legCount S := by
  simpa [Profile.Leg] using Fintype.card_congr s.arr.legEquiv

lemma index_bound : (Fintype.card s.lead.Index : ℝ) ≤ (legCount S : ℝ) * 2 + 1 := by
  rw [← length s]
  suffices ∀ j, Fintype.card (Round.Segment j) ≤ j * 2 + 1 by
    exact_mod_cast this s.profile.word.length
  intro j
  simp [Round.Segment]
  simpa using Fintype.card_subtype_le (fun _ : Unit => j = 0)

variable {s} {m}

lemma Matches.bound (h : Matches s ξ φ) (hd : s.Ready) (ha : s.lead.Soft W m A)
    (hr : 0 ≤ r) (hf : ∀ i, |φ i| ≤ S.n * r) :
    |(course s m).net φ - s.lead.bill ξ| ≤ W.err * r / 2 := by
  obtain ⟨ha, hm, hw⟩ := ha
  have ht : |Spiral.tip p φ| ≤ (legCount S : ℝ) * (S.n * r) := by
    rw [← length s]
    exact Spiral.tip_abs φ hf
  rw [Course.net, ← h.bill hd, ← Finset.sum_sub_distrib]
  have hs := shrink_nn p m
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _w : s.lead.Index, A * (2 * shrink p m * ((legCount S : ℝ) * (S.n * r))) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [show (course s m).code w = Spiral.code (back l) m (reads s w) from rfl,
        Spiral.code_ask _ _ rate, ← mul_sub, sub_sub_cancel_left, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * shrink p m)]
      gcongr
      exact hm _
    _ ≤ ((legCount S : ℝ) * 2 + 1) * (A * (2 * shrink p m * ((legCount S : ℝ) * (S.n * r)))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (index_bound s) (by positivity)
    _ ≤ _ := by
      rw [mul_div_right_comm]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw hr

lemma runs (hd : s.Ready) (ha : s.lead.Soft W m A) :
    (course s m).Runs (drum p m (legCount S) W.N) W where
  license w := by rw [← length s]; exact Spiral.license _ rate _ _
  legal hx := ⟨fun i => hx.face _, hx.tails⟩
  walk hx w := by rw [home]; exact (chain m hx).code_walk _ _
  bare hx := ⟨fun i => hx.face _, hx.tails⟩
  flat _ _ _ := rfl
  link _ _ _ h := ⟨fun i => h.face _, h.tails⟩
  lit h := ⟨fun i => h.face _, h.tails⟩
  dest h w i := by
    have t := Spiral.gleam (back l) m h.dest
    cases i
    · exact t
    · exact Move.dual.gleam t
  estimate hr x y hx hy h :=
    Matches.bound (by
      intro i
      rw [Pi.sub_apply, Pi.sub_apply, matches_card s m y, matches_card s m x])
      hd ha hr.1 fun i => (h.face (.inl i)).delta hr.1

end Lead
end Song

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
