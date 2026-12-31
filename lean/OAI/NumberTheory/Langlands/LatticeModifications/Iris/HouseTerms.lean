module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StoryProof

/-!
# Reading the terms of a house
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Worth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}

open PIT Custodian Supply Filter

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {r : PIT.Station I} {A : Atlas r h}
  {e : Eagle s Ω}


lemma Vista.flag (v : Vista e) (a : e.P.O.Fee) (c : Mask S) (u t : ℝ) :
    v.g.flag (here s e.P a) c u t = endpt e false a c u t := by
  funext z
  rw [Country.flag,v.mark]; rfl


namespace House

variable {w : House A e} {v : Vista e} {H J : Qty}
variable {F G : Filament I} {m : I → Marker}


namespace Standing

variable (k : w.Standing)
include k
variable [PrintingKit]

lemma mounted (d : Duet r (lx s) (ly s) F G m) :
    A.Readable w.z (A.stitch F G) (r.here (F.x + G.x)) :=
  k.split.stitch k.valid d

lemma pair (j : w.Awards v H J) {x y : ℚ}
    (d : Duet r (lx s) (ly s) F G m)
    (hx : 0 < x) (hy : 0 < y) (fy : F.x = x • H) (gy : G.x = y • J) :
    (A.fee w.x F).Pair (A.fee w.y G) (A.joint w.z F G) v.g where
  toGood := (k.mounted d).good id
  rectangle := k.split.equalizes k.valid d
  dominates := j.beats hx hy d fy gy _ _

lemma falls (v : Vista e) (d : Duet r (lx s) (ly s) F G m)
    {a : e.P.O.Fee} (ha : e.P.O.Valid a) (B : ℝ) :
    (A.joint w.z F G).Falls v.g (here s e.P a) B := by
  intro c u t D hu _ ht le
  unfold Tariff.flag
  rw [v.flag,v.flag]
  have match_ := k.story.nest a ha c hu ht le
  have small := StoryTools.small_endpt k.eagle false ha c hu.le ht.le
  have j := k.mounted d
  have z := Cord.Thrifty.of_pos j.desk j.pos
  exact z.chain (j.match_pay match_).1
    (j.below (j.paid match_.right) (j.paid small) le_sup_right)

lemma falls_zero (v : Vista e) (d : Duet r (lx s) (ly s) F G m) (B : ℝ) :
    (A.joint w.z F G).Falls v.g 0 B :=
  k.falls v d .zero B

lemma falls_paid (d : Duet r (lx s) (ly s) F G m)
    {x : ℝ} {f} (p : v.g.paid x f) (B : ℝ) :
    (A.joint w.z F G).Falls v.g f B := by
  obtain ⟨a,ha,rfl⟩ := v.paid p
  exact k.falls v d ha.valid B

lemma offset (v : Vista e) (d : Duet r (lx s) (ly s) F G m)
    (c : Mask S) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    let q := A.joint w.z F G
    let Q := A.wire F * A.wire G
    Q.Below (Q.delay A.W (q.mask v.g c a t))
      (q.mask v.g c (a + A.W/t) t) := by
  have hw := k.valid.instruments.pos.le
  have hj := add_nonneg ha (div_nonneg hw ht.le)
  have sf := small_link (s := s) (Ω ⊓ c) ha ht.le
  have sg := small_link (s := s) (Ω ⊓ c) hj ht.le
  have j := k.mounted d
  have z := Cord.Thrifty.of_pos j.desk j.pos
  dsimp only [Tariff.mask]
  rw [v.mark,v.mark]
  refine z.chain ((j.good id).add (Fair.of_smallFee sf) _ hw).2 ?_
  apply j.below (j.paid (sf.add (.const hw))) (j.paid sg)
  intro x
  rw [Pi.add_apply,link,link]
  split
  · rw [add_mul,div_mul_cancel₀ _ ht.ne']
  · rw [zero_add]
    exact hw

lemma deeper (v : Vista e)
    {F' G' m'} (d : Duet r (lx s) (ly s) F G m)
    (d' : Duet r (lx s) (ly s) F' G' m')
    {x y u : ℝ} {f h} (pf : v.g.paid x f) (ph : v.g.paid y h) (hu : 0 < u) :
    ∀ᶠ T in map e.depth atTop, ∀ c : Mask S, ∃ t : Stencil s.q.Pair,
      t.Admissible w.safe ∧
      (A.joint w.z F G).Backs t (v.g.flag h c u T) ∧
      (A.joint w.z F' G').Detects t f (v.g.flag (f+h) c u T) := by
  obtain ⟨a,ha,rfl⟩ := v.paid pf
  obtain ⟨b,hb,rfl⟩ := v.paid ph
  rw [eventually_map]
  filter_upwards [k.story.deep hu a b ha.valid hb.valid] with n hn c
  rw [show here s e.P a + here s e.P b = here s e.P (a+b) from rfl,v.flag,v.flag]
  obtain ⟨t,ht,g⟩ := hn c
  exact ⟨t,ht,(g _ _ (k.mounted d)).1,(g _ _ (k.mounted d')).2⟩

lemma falls_twice (v : Vista e) (d : Duet r (lx s) (ly s) F G m)
    {x y} {f h} (pf : v.g.paid x f) (ph : v.g.paid y h) (B : ℝ) :
    (A.joint w.z F G).Falls v.g (f+h) B := by
  obtain ⟨a,ha,rfl⟩ := v.paid pf
  obtain ⟨b,hb,rfl⟩ := v.paid ph
  exact k.falls v d (ha.valid.add hb.valid) B

end Standing
end House
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
