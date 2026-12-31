module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Coach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.TwistPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelNear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelProof
import OAI.NumberTheory.Langlands.AF

/-! # Correspondence from ground arrows to slot arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma cutExact (k : Kit l m) : (m.horiz false).realize.CutExact :=
  letI := k.compatible
  k.horiz.strong.d

lemma rank_ground (d : Depot a k) (i x) :
    R.rank ((d.ground i).g x) = 1 * m.H.rank x := by
  rw [one_mul]
  exact m.D.twist_rank ..

lemma rank_mail (d : Depot a k) (w) (hf : l.SlotOK 0 f) (i x) :
    R.rank ((d.mail w f i).g x) = f.mass * m.H.rank x :=
  (k.facts (hf.all_width _)).rank x

lemma can_lift [RelAPI] {r : RelSeq X.body Y.body} (hr : Post.Liftable d.ground U r) :
    ∃ h : Lift X Y, h.rel = r :=
  let ⟨g,h⟩ := X.base.exists_lifts Y.base hr
  ⟨⟨g,r,h⟩,rfl⟩

namespace Lift

variable (h : Lift X Y)
variable [RelAPI]

lemma exists_show (w) (hf : l.SlotOK 0 f) :
    ∃ α : Mor (X.slot w f).obj (Y.slot w f).obj, h.Shows hf α := by
  obtain ⟨α,g⟩ := (X.pay w hf).exists_lifts (Y.pay w hf)
    (liftable_slot k.facts (cutExact k) h.lifts.liftable w hf)
  exact ⟨α,⟨g⟩⟩

open Classical in
@[no_expose] def slot (w) (f) : Mor (X.slot w f).obj (Y.slot w f).obj :=
  if hf : l.SlotOK 0 f then (h.exists_show w hf).choose else 0

lemma slot_shows (w) (hf : l.SlotOK 0 f) : h.Shows hf (h.slot w f) := by
  rw [slot, dite_eq_left hf]
  exact (h.exists_show w hf).choose_spec

lemma slot_lifts (w) (hf : l.SlotOK 0 f) :
    (X.pay w hf).Lifts (Y.pay w hf) (Post.rel (d.mail w f) h.rel) (h.slot w f) :=
  (h.slot_shows w hf).lifts

lemma slot_eq {α} (hf : l.SlotOK 0 f)
    (hα : (X.pay w hf).Lifts (Y.pay w hf) (Post.rel (d.mail w f) h.rel) α) :
    h.slot w f = α :=
  ((h.slot_lifts w hf).near_iff hα).mp ((hα.near_iff hα).mpr rfl)

lemma same (g : Lift X Y) (e : h.core = g.core) (w) (hf : l.SlotOK 0 f) :
    h.slot w f = g.slot w f :=
  ((h.slot_lifts w hf).near_iff (g.slot_lifts w hf)).mp
    (Post.near_rel _ _ (d.rank_mail w hf)
      ((Post.near_rel_iff _ _ d.rank_ground one_ne_zero).mp
        ((h.lifts.near_iff g.lifts).mpr e)))

lemma ker (w) (hf : l.SlotOK 0 f) :
    rk ((X.slot w f).map (Y.slot w f) (h.slot w f)).ker =
      f.mass * rk (X.core.map Y.core h.core).ker := by
  refine tendsto_nhds_unique (h.slot_lifts w hf).rel.ker.tendsto_rk
    ((h.lifts.rel.ker.tendsto_rk.const_mul f.mass).congr fun i => ?_)
  rw [Post.rel, Post.rel, ← (d.ground i).exactG.sub_rel_ker,
    ← (d.mail w f i).exactG.sub_rel_ker, (d.ground i).rk_sub _ (d.rank_ground i),
    (d.mail w f i).rk_sub _ (d.rank_mail w hf i), one_mul]

lemma monic (hm : h.core.Monic) (w) (hf : l.SlotOK 0 f) :
    (h.slot w f).Monic := by
  rw [← (X.slot w f).monic_map_iff (Y.slot w f), Mor.monic_iff_ker]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [Sb.rk_bot, h.ker w hf, ((X.core.monic_map_iff Y.core _).mpr hm).ker, Sb.rk_bot, mul_zero]

lemma plays_iff (t : On X w) (u : On Y w) (β) :
    h.Plays t u β ↔ ∀ {f} (hf : l.SlotOK 0 f),
      t.ev hf ≫ₐ h.slot w f = β ≫ₐ u.ev hf :=
  ⟨fun p _ hf => p hf _ (h.slot_shows w hf),
   fun p _ hf _ g => (h.slot_eq hf g.lifts) ▸ p hf⟩

end Lift
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
