module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid.Shuttle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Fit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ProofRead
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Raw slot theorem from P1 separators

Last step: scalar contacts from the P1 row theorem. By shuttle,
for fixed slots and window it suffices to work at sufficiently
large widths.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {p : Nat.Primes} {j : ℤ} {F G : Profile K.G} {w a b : ℝ} {e : S.P.Eval p}
variable (C : R.Bundle)

/-- Monotonicity in duration. -/
public lemma Station.lens_le (s : S.Station p) {x} (h : x ≤ a) :
    e.elength (S.lens C w p a b F G) ≤ e.elength (S.lens C w p x b F G) := by
  rw [← (S.fast_slide C w p h b _).elength]
  refine e.elength_mono (le_inf ?_ ?_)
  · exact ((S.ferry_slide ..).mono inf_le_left).trans
      ((s.slide_sp C w h le_rfl _).trans_le inf_le_left)
  · exact ((S.ferry_slide ..).mono inf_le_right).trans
      ((s.slide_sp C w h le_rfl _).trans_le inf_le_left)

namespace Valid
variable [R.Ambient] [Arith.SpCylAPI] [Arith.ChargeTensorAPI]
variable [HaveTapeRank] [HaveTapeTransfer]
variable (s : S.Valid) (g : S.ReadLaw)
    (hp : p ∈ S.m.retained)
    (hw : F.mass + G.mass ≤ w)
include s g hp hw

private lemma cross [Arith.EvalRank] (t : Twin K p j F G) (h : S.Cross p j e F G (b-a)) :
    e.ele (S.aper C w p a b F) (S.aper C w p a b G) := by
  obtain ⟨d,k⟩ := s.vivid hp t.left_arc
  obtain ⟨v,le,vv⟩ := ((eventually_ge_atTop w).and k).exists
  have hv := (add_nonneg F.mass_nonneg G.mass_nonneg).trans (hw.trans le)
  obtain ⟨H,m,r⟩ := cross_aligned h
  have u := s.atPrime hp
  apply s.ele_width g C hp hw le
  apply (s.station hp).ele_of_scalar
  rw [vv.actual, ← (u.actual_laws hv ..).of_ae_eq m]
  exact u.sp_actual_aligned e hv (-j) r

variable [HaveTapeRow]

private lemma length_eq (hd : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0) (e : S.P.Eval p) :
    ∃ d : ℝ, ∀ a b, a ≤ b →
      (d ≤ b-a ∨ FitsPairs p (S.m.h p e) (b-a) (F ⊔ G)) →
      e.elength (S.lens C w p a b F G) = (∑' i, S.contact p i e F G)*C.rank := by
  obtain ⟨d,_,k⟩ := (s.atPrime hp).row.broad (F ⊔ G)
  obtain ⟨v,le,vv⟩ := ((eventually_ge_atTop w).and k).exists
  have hv := (add_nonneg F.mass_nonneg G.mass_nonneg).trans (hw.trans le)
  refine ⟨d, fun a b i fits => ?_⟩
  rw [s.lens_width g C hp hw le, (s.station hp).scalar_length]
  have z := (vv e a b i F G le_sup_left le_sup_right fits).excess
  have L := s.phase.label.kernel_laws s.phase.tape hv
  have u : S.l.spKernel p v a b (F ⊓ G) = ⊤ := by
    rw [Tape.Label.spKernel, L.of_ae_eq (meet_null hd), L.zero]
    exact (s.station hp).places.sp_top (Set.mem_singleton _) _ _ _
  rw [u, polarize S p e hd, s.mult, one_mul] at z
  rw [z]

private lemma upper (hd : ∀ᵐ z ∂K.κ, F z = 0 ∨ G z = 0) (a b) (e : S.P.Eval p) :
    e.elength (S.lens C w p a b F G) ≤ (∑' i, S.contact p i e F G)*C.rank := by
  obtain ⟨d,k⟩ := s.length_eq C g hp hw hd e
  let x := min (min a b) (b-d)
  have le : x ≤ min a b := min_le_left ..
  exact ((s.station hp).lens_le C (le.trans (min_le_left ..))).trans_eq
    (k x b (le.trans (min_le_right ..)) (.inl (le_sub_comm.mp (min_le_right ..))))

private lemma lens_length (t : Twin K p j F G) (h : S.Tall p j e F G (b-a)) :
    e.elength (S.lens C w p a b F G) = S.contact p j e F G * C.rank := by
  rcases lt_or_ge b a with neg|i
  · refine le_antisymm ?_ ?_
    · rw [← tsum_contact t]
      exact s.upper C g hp hw t.apart ..
    · have z : S.contact p j e F G = 0 := by
        apply contact_zero
        unfold Tall at h
        filter_upwards [h] with z hz
        by_contra! k
        exact (sub_neg.mpr neg).not_ge ((mul_nonneg
          (add_nonneg (F.nonneg _) (G.nonneg _)) (rate_pos ..).le).trans (hz k.1 k.2))
      rw [z, zero_mul]
      exact e.elength_nonneg _
  obtain ⟨f,r,l,m,k⟩ := tall_fits t h
  have t' := t.mono l.le m.le
  have w' := (add_le_add (mass_le l.le) (mass_le m.le)).trans hw
  have wn := (add_nonneg F.mass_nonneg G.mass_nonneg).trans hw
  obtain ⟨_,d⟩ := s.length_eq C g hp w' t'.apart e
  have e' := d a b i (.inr k)
  rw [tsum_contact t', contact_congr _ _ _ _ l m,
    lens, aper, aper, g.slot_congr wn l, g.slot_congr wn m] at e'
  exact e'

end Valid

public theorem raw_proof [Arith.EvalRank] [Arith.SpCylAPI] [Arith.ChargeTensorAPI]
    [HaveTapeRank] [HaveTapeTransfer] [HaveTapeRow] :
    RawAPI where
  laws s := by
    have g := s.readLaw
    refine ⟨s, g, s.heightLaw g, ?_⟩
    exact {
      radWin := fun C _ _ _ _ _ hp hq ne ha hv h => (s.transferArc g C hp hq ne ha hv h).carry
      upper := fun C _ _ _ _ hp hd hw => s.upper C g hp hw hd
      cross := fun C _ _ _ _ _ hp t hw _ _ _ => s.cross C g hp hw t
      lens := fun C _ _ _ _ _ hp t hw _ _ _ => s.lens_length C g hp hw t
    }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
