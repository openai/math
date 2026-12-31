module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
public import OAI.NumberTheory.Langlands.ULPlan.ScaleCard

/-!
# Sleeve isomorphisms tested by reach after specialization

Use absolute, possibly unbounded, prices. Once source and target prices
above each sleeve cutoff tie, the same holds after a film by exact prices
at each year. Thus a map which after film reaches down to the bottom clip
is enough: above both cutoffs the induced epis are then isos.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I}

namespace Bulk

variable {C D : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    [∀ i, Abel (D i)] [∀ i, Measured (D i)]

def card (b : Bulk U C) : b.plan.ScaleCard where
  cost i :=
    { toFun := fun X => b.factor i * len _ X
      zero := by simp
      nonneg := fun _ => mul_nonneg (b.nonneg i) ((len _).nonneg _)
      add := fun h => by rw [(len _).add h,mul_add] }
  weight i X := (ENNReal.ofReal_mul (b.nonneg i)).symm

variable {b : Bulk U C} {d : Bulk U D} [Serre.Available.{0}]

lemma Rinse.Level.quote {p : b.Rinse d} (h : p.Level) :
    ∀ᶠ i in U.f, ∀ s, d.card.cost i (p.w i s).quot = b.card.cost i s.quot := by
  unfold Level Flat at h
  filter_upwards [h] with i k s
  have a := (Langlands.len _).sb_add_quot s
  have b' := (Langlands.len _).sb_add_quot (p.w i s)
  change rk (p.w i s) + _ = _ at b'
  rw [(p.w i).length,(p.w i).rk_apply,← a, mul_add] at b'
  change _ = (p.w i).scale * rk s + _ at b'
  change d.factor i * Langlands.len _ _ = b.factor i * Langlands.len _ _
  rw [add_left_cancel b', ← mul_assoc,k]

lemma tie_down {p q : b.Rinse d} (h : p.Level) (k : q.Level)
    {S : Sb p.X} {T : Sb q.X} (e : b.card.Tie S.quot T.quot) :
    d.card.Tie (p.down S).quot (q.down T).quot := by
  obtain ⟨s,rfl⟩ := b.plan.sub_surjective _ S
  obtain ⟨t,rfl⟩ := b.plan.sub_surjective _ T
  rw [p.down_sub,q.down_sub,d.card.quote]
  apply ((b.card.quote ..).mp e).congr'
  filter_upwards [h.quote,k.quote] with i a b
  rw [a,b]

end Bulk

namespace Coat.Reel

variable [Serre.Available.{0}]
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}
variable (v : Reel e m p n)
variable (x y : Sleeve e m)

def low : Sb (v.read x.base) := (v.plate x.base).piece.down x.window.lo

def high : Sb (v.read x.base) := (v.plate x.base).piece.down x.window.hi

theorem low_le_high : v.low x ≤ v.high x :=
  (v.plate x.base).piece.mono x.window.lo_le_hi

theorem strip_lo :
    (v.q x.strip).lo = (v.q x.base).pull (v.low x) := by
  calc
    _ = (v.rinse x.base).down x.strip.q.lo := (v.plate x.strip).lo.symm
    _ = _ := by
      rw [x.q_eq,Sq.seq_lo]
      exact (v.plate x.base).pull _

theorem strip_hi :
    (v.q x.strip).hi = (v.q x.base).pull (v.high x) := by
  calc
    _ = (v.rinse x.base).down x.strip.q.hi := (v.plate x.strip).hi.symm
    _ = _ := by
      rw [x.q_eq,Sq.seq_hi]
      exact (v.plate x.base).pull _

def Reaches (f : Mor x.base.obj y.base.obj) :=
  (v.map x.base y.base f).range ⊔ v.low y = ⊤

variable {x y}

theorem reaches {f} {g} (hg : y.base.Visible p y.base g)
    (low : g.range ≤ y.window.lo)
    (top : (v.map x.base y.base f).range ⊔ (v.map y.base y.base g).range = ⊤) :
    v.Reaches x y f := by
  refine top_unique (top.ge.trans (sup_le_sup le_rfl ?_))
  erw [← Mor.push_top,← (v.plate y.base).piece.down_top]
  exact (v.plays_map hg).tracks.inc (S:=⊤)
    ((Mor.push_top g).le.trans low)

theorem iso {f : x.Cells y} {g} (read : x.Reads y p f g)
    (lo : m.card.Tie x.window.lo.quot y.window.lo.quot)
    (hi : m.card.Tie x.window.hi.quot y.window.hi.quot)
    (reach : v.Reaches x y (x.total y f)) :
    Mor.IsIso (v.map x.strip y.strip g) := by
  let t := v.map x.base y.base (x.total y f)
  have top : t.range ⊔ v.high y = ⊤ :=
    top_unique ((show t.range ⊔ _ = ⊤ from reach).ge.trans (sup_le_sup le_rfl (v.low_le_high y)))
  have carry := Sq.Square.carries read.sends
  have plays := (v.plays_map read.visible).tracks
  have a : t.pull (v.low y) = v.low x :=
    (Bulk.tie_down (v.plate_level x.base) (v.plate_level y.base) lo).pullback
      (plays.inc carry.lo) reach
  have b : t.pull (v.high y) = v.high x :=
    (Bulk.tie_down (v.plate_level x.base) (v.plate_level y.base) hi).pullback
      (plays.inc carry.hi) top
  have b' : t.push (v.high x) ⊔ v.low y = v.high y := by
    rw [← b,Mor.push_pull,inf_sup_assoc_of_le _ (v.low_le_high y),
      show t.range ⊔ _ = ⊤ from reach,inf_top_eq]
  obtain ⟨d,h,k⟩ := read.visible
  have sq := v.map_square h k
  have l : x.strip.Fits y.strip d g := by
    rw [Strip.Fits,x.q_eq,y.q_eq]
    exact k.horiz read.sends
  have sq' : (v.q x.strip).Square (v.q y.strip) (v.edge x.base y.base d) _ :=
    v.map_square (r:=x.strip) (s:=y.strip) h l
  apply Mor.Monic.isIso
  · erw [sq'.monic_iff, v.strip_lo y]
    have e : (v.q x.strip).hi = (v.q x.base).hi ⊓ (v.q x.strip).hi := by
      rw [v.strip_hi,inf_of_le_right ((v.q x.base).pull_le_hi _)]
    erw [e,← inf_assoc,← sq.pull_pull,a,← v.strip_lo,
      inf_of_le_left (v.q x.strip).lo_le_hi]
  · have e := congrArg (v.q y.base).pull b'
    erw [(v.q _).pull_sup,sq.pull_push, sup_assoc,
      sup_of_le_right ((v.q y.base).lo_le_pull _)] at e
    erw [sq'.epic_iff,v.strip_hi x,v.strip_lo y,v.strip_hi y]
    exact e

end Coat.Reel
end OAI.NumberTheory.Langlands.LatticeModifications
