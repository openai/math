module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rich
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.HeightLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.Profile.Weight
import Mathlib.Data.EReal.Operations

/-!
# Concentration for a priced profile

Assume the full-slot height formula (suppressing its constant term,
`Priced`). Then

* every radix over an arc is a shuttle away from its own place;
* in degree-zero vertical gauge we get the read height formula
  and the growth estimate for under-reads.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory
open scoped NNReal

variable {R : Arith} {K : Sky} {S : Seat R K} {C : R.Bundle}
variable {F G : Profile K.G} {X Y : S.Ink C}
variable {W v w : ℝ} {p q : Nat.Primes}

public lemma moment_eq (h : F.toFun =ᵐ[K.κ] G) : F.moment = G.moment :=
  integral_congr_ae (h.mono fun _ e => congrArg (_ * ·) e)

private lemma residual (h : G.toFun ≤ᵐ[K.κ] F) :
    ∃ f : Profile K.G,
      F.moment - G.moment = f.moment ∧
      f.mass ≤ F.mass - G.mass ∧
      ∀ {M : Set K.Z} (hm : MeasurableSet M),
        (f.restrict hm).mass ≤ (F.restrict hm).mass - (G.restrict hm).mass := by
  let f := F - G
  have e : (f+G).toFun =ᵐ[K.κ] F := by
    filter_upwards [h] with z k
    change max (F z - G z) 0 + G z = F z
    rw [max_eq_left (sub_nonneg.mpr k), sub_add_cancel]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← moment_eq e, Profile.moment_add, add_sub_cancel_right]
  · rw [le_sub_iff_add_le, ← Profile.mass_add]
    exact mass_le e.le
  · intro M hm
    rw [le_sub_iff_add_le, ← Profile.mass_add, ← restrict_add]
    apply mass_le
    rw [Profile.coe_restrict, Profile.coe_restrict]
    filter_upwards [e] with z hz
    by_cases k : z ∈ M <;> simp [Set.indicator, k, hz]

namespace ReadLaw
variable (g : S.ReadLaw)
include g

private lemma bot_moment : (S.occ C F ⊥).moment = 0 :=
  (moment_eq (G := 0) (g.occ_bot C F)).trans Profile.moment_zero

private lemma fill_moment : (S.occ C F (S.fill C F)).moment = F.moment*C.rank := by
  let c : ℝ≥0 := ⟨C.rank, R.rank_nonneg _⟩
  rw [moment_eq (G := c • F) (g.occ_fill C F), Profile.moment_smul]
  exact mul_comm _ _

end ReadLaw

namespace Ladder

private lemma read (hx : S.Read C F X) (hy : S.Read C F Y)
    (le : ∀ w, F.mass < w → Y w ≤ X w) :
    S.Ladder C F X Y F.mass where
  lower := hy
  fits := hx.le_slot
  le := le _
  carries hq hv h := (hx.rad hq hv h).le

private lemma under (u : S.Under C F X W G) : S.Ladder C F X ⊥ W where
  lower := S.read_bot ..
  fits := u.le_slot
  le _ := bot_le
  carries := u.rad

end Ladder

variable [LengthComplete R.G]
variable (s : S.Valid) (g : S.ReadLaw)
include s g

private lemma rich_read (hx : S.Read C F X) (hy : S.Read C F Y)
    (le : ∀ w, F.mass < w → Y w ≤ X w)
    (hq : q ∈ S.m.retained) (ha : Arc K q F) (hv : F.mass < v) :
    Lens.Rich v ((S.occ C F X).moment - (S.occ C F Y).moment) (S.loss C q q X Y) := by
  obtain ⟨f,e,e₁,e₂⟩ := residual (g.occ_mono hy hx hv (le v hv))
  rw [e, ← add_zero f.moment, ← zero_mul (0:ℝ)]
  refine (Ladder.read hx hy le).rich s g.toGeneric hq ha hv le_rfl le_rfl
    (.of_forall fun _ _ => (Real.exp_pos _).le) ?_
  filter_upwards [eventually_gt_atTop F.mass] with w hw
  rw [g.rk_read hx hw, g.rk_read hy hw, add_zero]
  refine ⟨e₁, fun hm => ?_⟩
  rw [g.rk_mask hx hw, g.rk_mask hy hw]
  exact e₂ hm

private lemma rich_toll (hq : q ∈ S.m.retained) (ha : Arc K q F) (hv : F.mass < v) :
    Lens.Rich v (F.moment*C.rank) (S.toll C F q q) := by
  have h := rich_read s g (g.read_fill C F) (S.read_bot ..) (fun _ _ => bot_le) hq ha hv
  rw [g.fill_moment, g.bot_moment, sub_zero] at h
  exact h

private lemma rich_under (u : S.Under C F X W G)
    {r c : ℝ} (hr : 0 ≤ r) (he : ∀ w, W < w → G.mass + r ≤ rk (X w))
    (hc : 0 ≤ c) (lo : ∀ᵐ z ∂K.κ, F z ≠ 0 → c ≤ Real.exp z.1.toAdd)
    (hq : q ∈ S.m.retained) (ha : Arc K q F) (hv : F.mass < v) :
    Lens.Rich v (G.moment+c*r) (S.loss C q q X ⊥) := by
  refine (Ladder.under u).rich s g.toGeneric hq ha hv hr hc lo ?_
  filter_upwards [eventually_gt_atTop W] with w hw
  simp only [Pi.bot_apply, bot_inf_eq, rk_emit_bot, sub_zero]
  exact ⟨he w hw, fun hm => u.rank hw hm⟩

namespace Priced

variable (P : S.Priced C F)
include P

public lemma transfer (hq : q ∈ S.m.retained) (ha : Arc K q F) (hv : F.mass < v) (h : v ≤ w)
    (hp : S.Station p) (cp : (S.P.place q).Coprime (S.P.place p)) :
    S.Shuttle C q v w p F := by
  obtain ⟨r,b,c,d⟩ := (s.frequently_retained.and_eventually
    ((eventually_arc K F).and (eventually_cofinite_ne q))).exists
  exact P.shuttle s g.toGeneric (s.phase.subset hq) (s.phase.subset b) (Ne.symm d) hv
    (rich_toll s g hq ha hv) (rich_toll s g b c hv) hp cp h

private lemma rel (l : S.Ladder C F X Y W)
    (hq : q ∈ S.m.retained) (hv : F.mass < v) (hw : W < w) (h : v ≤ w)
    {k : ℝ} (rich : Lens.Rich v k (S.loss C q q X Y)) :
    S.ht C v (S.rad C q v w (X w)) + S.ht C w (Y w) + ↑((w-v)*k : ℝ) ≤
      S.ht C v (Y v) + S.ht C w (X w) := by
  obtain ⟨r,b,c,d⟩ := (s.frequently_retained.and_eventually
    ((eventually_arc K F).and (eventually_cofinite_ne q))).exists
  have i := s.phase.subset b
  have j := s.phase.subset hq
  exact l.relative s j hv hw h i
    (fun _ le => P.transfer s g b c (hv.trans_le h) le (s.station hq)
      (s.phase.tape.places.coprime i j d)) rich

variable (zero : ∀ w, F.mass < w → S.ht C w ⊥ = 0)
include zero

public lemma lower (u : S.Under C F X W G)
    {r c : ℝ} (hr : 0 ≤ r) (he : ∀ w, W < w → G.mass + r ≤ rk (X w))
    (hc : 0 ≤ c) (lo : ∀ᵐ z ∂K.κ, F z ≠ 0 → c ≤ Real.exp z.1.toAdd)
    (hq : q ∈ S.m.retained) (ha : Arc K q F)
    (hv : F.mass < v) (hw : W < w) (h : v ≤ w) :
    S.ht C v (S.rad C q v w (X w)) + ↑((w-v)*(G.moment+c*r) : ℝ) ≤
      S.ht C w (X w) := by
  have k := P.rel s g (Ladder.under u) hq hv hw h (rich_under s g u hr he hc lo hq ha hv)
  rwa [Pi.bot_apply, Pi.bot_apply, zero _ hv, zero _ (hv.trans_le h), add_zero, zero_add] at k

omit zero in
private lemma both (hx : S.Read C F X) (hy : S.Read C F Y)
    (le : ∀ w, F.mass < w → Y w ≤ X w) (hv : F.mass < v) (h : v ≤ w) :
    S.ht C v (X v) + S.ht C w (Y w) +
        ↑((w-v)*((S.occ C F X).moment - (S.occ C F Y).moment) : ℝ) ≤
      S.ht C v (Y v) + S.ht C w (X w) := by
  obtain ⟨q,hq,ha⟩ := (s.frequently_retained.and_eventually (eventually_arc K F)).exists
  rw [← hx.rad (s.phase.subset hq) hv h]
  exact P.rel s g (Ladder.read hx hy le) hq hv (hv.trans_le h) h (rich_read s g hx hy le hq ha hv)

omit [LengthComplete R.G] s g P zero in
private lemma shift {a b c d : ℝ} {x y : EReal} (e : a+c = b+d)
    (h : x + a ≤ y + b) : x - ↑c ≤ y - ↑d := by
  have k := add_le_add h (le_refl (↑(-c-a : ℝ) : EReal))
  rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add,
    show a+(-c-a) = -c by ring, show b+(-c-a)= -d by linarith] at k
  simpa only [sub_eq_add_neg, EReal.coe_neg] using k

private lemma adjusted (hx : S.Read C F X) (hv : F.mass < v) (h : v ≤ w) :
    S.ht C v (X v) - ↑(v*(S.occ C F X).moment : ℝ) =
    S.ht C w (X w) - ↑(w*(S.occ C F X).moment : ℝ) := by
  have hw := hv.trans_le h
  apply le_antisymm
  · have k := P.both s g hx (S.read_bot ..) (fun _ _ => bot_le) hv h
    rw [g.bot_moment, Pi.bot_apply, Pi.bot_apply, zero _ hv, zero _ hw,
      sub_zero, add_zero, zero_add] at k
    exact shift (a := (w-v)*(S.occ C F X).moment) (b := 0) (by ring)
      (by rwa [EReal.coe_zero, add_zero])
  · have k := P.both s g (g.read_fill C F) hx (fun _ t => hx.le_slot t) hv h
    obtain ⟨_,f⟩ := P
    rw [g.fill_moment, fill, fill, f _ hv, f _ hw, zero _ hv, zero _ hw,
      zero_add, zero_add, add_comm _ (S.ht C w (X w)), add_assoc, ← EReal.coe_add] at k
    exact shift (by ring) k

public lemma affine (hx : S.Read C F X) (hw : F.mass < w) :
    S.ht C w (X w) = S.xi C F X + ↑(w*(S.occ C F X).moment : ℝ) := by
  have e : S.xi C F X = S.ht C w (X w) - ↑(w*(S.occ C F X).moment : ℝ) := by
    rcases le_total (F.mass+1) w with h|h
    · exact P.adjusted s g zero hx (lt_add_one _) h
    · exact (P.adjusted s g zero hx hw h).symm
  rw [e, EReal.sub_add_cancel]

end Priced
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
