module

public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DiffLoss
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp.QLSharp
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow

/-!
# Radix loss on the tape

On every regular quotient we control not the total losses but **differences** between
the v-losses of two parallel radices. This stronger invariant is additive over a
partition into boxes (commuting squares for loss with a common diagonal);
no affinity needed for the pieces. Thus concentration as soon as we have exact
quotient degree for the whole.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace SlotLaws

variable [Ambient R] (h : SlotLaws l) (ht : t.Valid) (hl : l.Valid)
variable {p q : Nat.Primes} {u w : ℝ} {f g : Profile G}

include h ht hl

local notation "T" => Port.S (Port.tape (L := L)) t
local notation "F" => Port.F (Port.tape (L := L)) l
local notation "Fits" => Port.Fits (Port.tape (L := L))

theorem diagonal (hf : Fits w (f ⊔ g)) (hr : l.Regular (f ⊔ g)) (d : Disjoint f g)
    (rat : ((T w).bip (T w)).Rational ((F w f).prod (F w g))) :
    (T w).QIso ((T w).bip (T w)) (bip.lift (aid _) (aid _))
      (F w (f ⊔ g)) ((F w f).prod (F w g)) := by
  suffices k : ((T w).map ((T w).bip (T w)) (bip.lift (aid _) (aid _))).QuotIso
      (F w (f ⊔ g)) ((F w f).prod (F w g)) from ⟨h.rational hf.valid hr,rat,k.pull,k.range⟩
  apply Mor.GapAdj.of_pull (Mor.gap_gc _)
  · rw [Bundle.map_lift, Bundle.map_aid, Sb.prod, Mor.pull_inf, ← Mor.seq_pull,
      ← Mor.seq_pull, bip.lift_fst, bip.lift_snd, Mor.aid_pull, Mor.aid_pull]
    exact ((hl.kernel_laws ht hf.valid).sup f g).symm
  · have prod (x y : (T w).Cut) : rk (x.prod y) = rk x + rk y := (len R.G).sb_prod x y
    have e := Profile.mass_sup_add_mass_inf f g
    rw [d.eq_bot, show (⊥ : Profile G) = 0 from rfl, Profile.mass_zero, add_zero] at e
    rw [prod, ← Sb.prod_top_top,prod, h.rank hf, h.rank (hf.mono le_sup_left),
      h.rank (hf.mono le_sup_right), show rk (⊤ : (T w).Cut) = (T w).rank from Sb.rk_top _, e]
    exact le_of_eq (by ring)

variable [Bundle.HaveQLoss R] [TotalKit R]
variable (hp : p ∈ t.uses) (hq : q ∈ t.uses) (hw : u ≤ w)
include hp hq hw

local notation "v" => P.place p
local notation "ρ" n:arg => Port.rad Port.tape t n u w
local notation "D" z:arg => Bundle.diffLoss (T w) v (ρ p) (ρ q) (F w z)

theorem diff_sup (d : Disjoint f g) (rf : l.Regular f) (rg : l.Regular g)
    (hs : Fits u (f ⊔ g)) :
    D (f ⊔ g) = D f + D g := by
  have hf := hs.mono le_sup_left
  have hg := hs.mono le_sup_right
  have r := rf.sup hl ht rg
  have fp := h.radIso hf rf hp hw
  have fq := h.radIso hf rf hq hw
  have gp := h.radIso hg rg hp hw
  have gq := h.radIso hg rg hq hw
  have nat (n) : ρ n ≫ₐ bip.lift (aid _) (aid _) =
      bip.lift (aid _) (aid _) ≫ₐ bip.map (ρ n) (ρ n) := by
    rw [bip.map, bip.seq_lift, bip.seq_lift]
    simp
  rw [← fp.diff_bip fq gp gq]
  exact (h.radIso hs r hp hw).diff_square (h.radIso hs r hq hw) (fp.bip gp) (fq.bip gq)
    (h.diagonal ht hl hs r d (fp.bip gp).src)
    (h.diagonal ht hl (hs.up hw) r d (fp.bip gp).tgt)
    (nat p) (nat q) v

variable (ne : p ≠ q)
include ne

omit [Ambient R] hl in
theorem diff_box (rf : l.Regular f) {B : Box L} (le : f ≤ B.profile) (hf : Fits u f) :
    D f = t.mult * f.moment * (w - u) := by
  have k : (Port.slot B).Fits u f := le
  have ap := h.radIso k rf hp hw
  have aq := h.radIso k rf hq hw
  have lp : ((Port.slot B).S t w).LossAt v
      ((Port.slot B).rad t p u w) ((Port.slot B).F l w f) :=
    (ht.sharp B hp hw).lossAt _
  have sub := (Port.slot B).le_tape
  unfold Bundle.LossAt at lp
  rw [(h.radIso hf rf hp hw).diff_square (h.radIso hf rf hq hw) ap aq
      (h.resIso hf rf sub k) (h.resIso (hf.up hw) rf sub (k.up hw))
      (Port.rad_res ht hf.valid hp sub hw)
      (Port.rad_res ht hf.valid hq sub hw),
    Bundle.diffLoss, lp, ap.degree,
    aq.disjoint ((ht.sharp B hq hw).lossAt _) (ht.places.coprime hp hq ne), sub_zero]
  exact h.affine_slot rf le

theorem diff_tape (rf : l.Regular f) (hf : Fits u f) :
    D f = t.mult * f.moment * (w - u) := by
  let Q (z : Profile G) := l.Regular z ∧
    (Fits u z → D z = t.mult * z.moment * (w - u))
  have box (B : Box L) (z) (rz : l.Regular z) (le : z ≤ B.profile) : Q z :=
    ⟨rz, h.diff_box ht hp hq hw ne rz le⟩
  suffices Q f from this.2 hf
  apply Box.tiny_induction (P := Q) ht.pos zero_lt_one
  · exact box ⟨⟨0,L,ht.pos,by simp⟩,1,one_pos⟩ 0 (hl.regular_zero ht) bot_le
  · intro B _
    exact box B _ (rf.inf hl ht (hl.regular_profile ht B)) inf_le_right
  · rintro a b d ⟨ra,ha⟩ ⟨rb,hb⟩
    refine ⟨ra.sup hl ht rb, fun k => ?_⟩
    have e := Profile.moment_sup_add_moment_inf a b
    rw [d.eq_bot, show (⊥ : Profile G) = 0 from rfl, Profile.moment_zero,add_zero] at e
    rw [h.diff_sup ht hl hp hq hw d ra rb k, ha (k.mono le_sup_left),
      hb (k.mono le_sup_right), e]
    ring

omit hp hq hw ne

/-- Concentration of radix loss. -/
theorem radLoss (port : Port L) : RadLoss l port := by
  intro u w f p rf b hp hw
  cases port with
  | slot B => exact (ht.sharp B hp hw).lossAt _
  | tape =>
    obtain ⟨q,hq,ne⟩ := ht.exists_other p
    apply (h.radIso b.fits rf.regular hp hw).of_diff (h.radIso b.fits rf.regular hq hw)
    rw [h.affine rf b (b.up hw), h.diff_tape ht hl hp hq hw ne.symm rf.regular b.fits]

end SlotLaws

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
