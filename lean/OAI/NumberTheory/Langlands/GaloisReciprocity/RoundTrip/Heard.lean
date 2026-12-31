module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Ghost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Incidence
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaintWidth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Cleared ghosts give actual lights (flat ink)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {t : Terrain}
  {R : Arith} {P : PrimePlaces R} {T : ETape P L}
  {σ : Roster} {v v' : Venue f}


namespace Ghost
variable (g : Ghost T) (h : T.Valid) {B C : Box L} {w : ℝ}

include h in
lemma rank_inf (b : B.mass < w) :
    rk (g.piece w ⊓ (T.evG B w).range) = g.size * B.mass := by
  rw [← Mor.push_pull, ← g.slot _ b]
  exact (len _).sb_push_monic (h.evG_monic b) _

section Local
open Arith
variable [ETape.SlotRichAPI] [R.Full]
include h

lemma partner (b : B.mass < w) (p : Nat.Primes) (a c : ℝ) :
    ∃ C : Box L, B.mass + C.mass = w ∧
      Disjoint (P.sp p a c (T.T w) (T.evG B w).range)
        (P.sp p a c (T.T w) (T.evG C w).range) := by
  have rich := ETape.SlotRichAPI.rich h (B.mass_pos.trans b) Set.univ
  obtain ⟨C,s,k⟩ := Fwd.partner_off rich.short b p
  refine ⟨C,s.2,?_⟩
  by_cases e : a < c
  · have := h.places.spec (p := p) trivial
    have l : width a c = width 0 (c-a) := by simp [width]
    rw [disjoint_iff]
    apply ((P.place p).translate l (T.T w).obj).injective
    unfold PrimePlaces.sp
    rw [OrderIso.map_inf, OrderIso.map_bot, Specialization.translate_sp, Specialization.translate_sp]
    exact disjoint_iff.mp (rich.local_pair trivial s k (by linarith))
  · have x : ⊥ = P.sp p a c (T.T w) (T.evG B w).range := by
      refine eq_of_le_of_rk_ge bot_le ?_
      rw [h.places.rk_sp trivial, rk_sb_bot, width, max_eq_right (by linarith), zero_mul]
    rw [← x]; exact disjoint_bot_left

lemma sp_inf (b : B.mass < w) (p : Nat.Primes) (a c : ℝ) :
    P.sp p a c (T.T w) (g.piece w ⊓ (T.evG B w).range) =
      P.sp p a c (T.T w) (g.piece w) ⊓ P.sp p a c (T.T w) (T.evG B w).range := by
  obtain ⟨C,s,d⟩ := partner h b p a c
  have k : C.mass < w := by linarith [B.mass_pos]
  have m := h.places.sp_mono (p := p) trivial a c (T.T w)
  refine eq_of_le_of_rk_ge (le_inf (m inf_le_left) (m inf_le_right)) ?_
  let X := P.sp p a c (T.T w) (g.piece w) ⊓ P.sp p a c (T.T w) (T.evG B w).range
  let Y := P.sp p a c (T.T w) (g.piece w ⊓ (T.evG C w).range)
  change rk X ≤ _
  apply le_of_add_le_add_right (a := rk Y)
  have dx : Disjoint X Y := d.mono inf_le_right (m inf_le_right)
  rw [← Ranked.rk_sup_add_rk_inf, disjoint_iff.mp dx, rk_sb_bot, add_zero]
  have le : X ⊔ Y ≤ P.sp p a c (T.T w) (g.piece w) := sup_le inf_le_left (m inf_le_left)
  refine (rk_mono le).trans (le_of_eq ?_)
  dsimp only [Y]
  simp_rw [h.places.rk_sp (p := p) trivial]
  rw [g.rank (B.mass_pos.trans b).le, g.rank_inf h b, g.rank_inf h k, ← s]; ring

lemma sp_pull (b : B.mass < w) (p : Nat.Primes) (a c : ℝ) :
    P.sp p a c (T.S B w) ((T.evG B w).pull (g.piece w)) =
      (T.evR p B w a c).pull (P.sp p a c (T.T w) (g.piece w)) := by
  apply (h.evR_monic p b a c).push_injective
  rw [Mor.push_pull]
  have := h.places.spec (p := p) trivial
  have sat := h.ev_sat b
  unfold ETape.evR PrimePlaces.sp ETape.evG
  rw [(P.spec p).push_sp_sat _ _ _ _ sat, Mor.push_pull,
    ← (P.spec p).sp_range_sat a c (T.S B w) _ sat]
  exact g.sp_inf h b p a c

end Local

def raw : Glyph t T := fun X w => (T.evG X w).pull (g.piece w)

def glyph (g : Ghost T) (h : T.Valid) : Glyph t T := g.raw.expand h.fit

include h in
lemma raw_pure : (g.raw (t := t)).Pure .broad where
  stable := by
    intro p X u w bu bw le
    have pu := (X.val.mass_pos.trans bu).le
    unfold raw
    refine eq_of_le_of_rk_ge ?_ ?_
    · rw [← Mor.push_le_iff, ← Mor.seq_push, ← h.ev_radTG _ _ pu le,
        Mor.seq_push, Mor.push_pull]
      exact ((T.radTG p u w).push_mono inf_le_left).trans (g.rad p pu le)
    · have iso := h.fit.radG_iso p X le
      have e (y) : rk ((T.radSG p X u w).push y) = rk y :=
        (len _).sb_push_monic iso.monic _
      rw [e, g.slot _ bu, g.slot _ bw]
  restrict := by
    intro X Y w bx _ le
    unfold raw
    rw [← Mor.seq_pull, h.res_evG le (X.val.mass_pos.trans bx).le]
  split := by
    intro X Y Z w s bx
    have k := s.mass
    change _ < _ at bx
    have by' : Y.val.mass < w := by linarith [Z.val.mass_pos]
    have bz : Z.val.mass < w := by linarith [Y.val.mass_pos]
    unfold raw
    rw [g.slot _ bx, g.slot _ by', g.slot _ bz, k, mul_add]

lemma pure : (g.glyph h (t := t)).Pure .full :=
  (g.raw_pure h).expand _

lemma broad {X : t.Frame L} (b : X.val.mass < w) :
    g.glyph h X w = (T.evG X w).pull (g.piece w) :=
  (g.raw_pure h).stable.expand_eq h.fit b

lemma backed (c : g.clear) : (g.glyph h (t := t)).Backed .full := by
  refine Glyph.Backed.expand h.fit ?_ (g.raw_pure h).stable
  refine ⟨_,_,fun p => c _ p,g.rank,fun b => g.slot _ b,g.rad,?_⟩
  exact fun _ _ => Mor.push_le_iff.mpr le_rfl

variable [R.Full]

lemma cheap [ETape.RankAPI] [ETape.DepthAPI] (c : g.clear) :
    (g.glyph h (t := t)).Cheap .full T.mult := by
  intro ε hε
  obtain ⟨k,hk⟩ := h.fit.cheap
  refine ⟨Glyph.htariff k t.L, fun X e => ⟨g.glyph h X _,?_,?_⟩⟩
  · rw [dist_self]
    exact mul_nonneg (mul_nonneg hε.le h.mult_pos.le) X.val.pos.le
  · have z := (g.backed h c).tariff h.fit hk (g.pure h).stable X
    rw [e] at z
    exact z

variable [ETape.SlotRichAPI] (p : t.good)

def ink (g : Ghost T) (h : T.Valid) (p : t.good) : Ink t T p :=
  fun _ X w a c => P.sp p a c (T.S X w) (g.glyph h X w)

lemma ink_broad (j) {X : t.Frame L} (b : X.val.mass < w) (a c : ℝ) :
    g.ink h p j X w a c = (T.evR p X w a c).pull (P.sp p a c (T.T w) (g.piece w)) := by
  rw [ink, g.broad h b, g.sp_pull h b]

lemma ink_for : (g.ink h p).For .full (g.glyph h) := by
  obtain ⟨q,n⟩ := exists_ne p.val
  have s := (g.pure h (t := t)).stable
  refine Ink.Checked.full h.fit ?_ s n
    (fun _ Y _ _ _ => h.fit.away_sp n (s.flow h.fit q Y) _ _)
  have := h.places.spec (p := p) trivial
  refine ⟨fun _ _ _ _ => ⟨0,rfl⟩,fun _ _ _ _ _ => ⟨0,rfl⟩,?_,?_,?_,?_⟩
  · intro j X Y _ _ _ le
    obtain ⟨w,b,k⟩ := Zone.broad.two X Y
    exact ⟨w,by rw [g.ink_broad h p j b, g.ink_broad h p j k,
      ← Mor.seq_pull, h.res_evR p le (X.val.mass_pos.trans b).le]⟩
  · intro j X Y _ _ _ cr
    obtain ⟨w,b,k⟩ := Zone.broad.two X Y
    refine ⟨w,?_⟩
    rw [g.ink_broad h p _ b, g.ink_broad h p j k, ← Mor.seq_pull]
    unfold ETape.evR
    rw [h.cross_ev cr (X.val.mass_pos.trans b).le]
  · exact fun _ _ _ _ _ ab bc => ⟨0,(P.spec p).slide_prefix_pull_sp ab bc _ _⟩
  · exact fun _ _ _ _ _ ab bc => ⟨0,(P.spec p).slide_suffix_push_sp ab bc _ _⟩

end Ghost

variable {I : Type}

def paint (h : T.Valid) (g : I → Ghost T) : Paint (.flat I) t T where
  glyph | .one i => (g i).glyph h
  ink p | .one i => (g i).ink h p

variable [ETape.SlotRichAPI] [ETape.RankAPI] [ETape.DepthAPI]

lemma warm [R.Full] (h : T.Valid) {g : I → Ghost T} (hc : ∀ i, (g i).clear) :
    (paint (t := t) h g).Warm .full := by
  constructor
  · rintro _ ⟨i⟩; exact (g i).pure h
  · rintro _ ⟨i⟩; exact (g i).cheap h (hc i)
  · rintro p _ ⟨i⟩; exact (g i).ink_for h p
  · rintro p _ ⟨i⟩ _ _ _ _ _ _ _; rfl
  · rintro _ ⟨i⟩; exact (g i).backed h (hc i)

public theorem heard : Heard f t := by
  intro v D x hx hu g hc
  refine ⟨⟨_, x.g.sum (paint x.valid g), x.valid⟩,
    hx.sum (warm x.valid hc), rfl, ?_⟩
  intro X z a
  let k : Glyph t x.T := x.g.glyph z
  have k0 : k.Pure .full := hx.pure z
  change rk (k X 0 ⊓ (g a).glyph x.valid X 0) / (x.mass * X.val.mass) = _
  rw [hu, one_mul]
  have h := x.valid.fit
  have e := h.flow_rk ((k0.stable.flow h primeTwo X).inf
    (((g a).pure x.valid).stable.flow h primeTwo X)) 0 (X.val.mass + 1)
  rw [e, (g a).broad x.valid (lt_add_one _)]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
