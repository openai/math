module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stocking
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Seat
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Banner

/-!
# The point-and-bump trick for the rank upper bound

Producer of knit conditions in the graded annual category.
We need no arbitrary composition on the base: only two facts about
the poses on our ray and its bump. Consecutive downshifts compose,
and the bump-then-down composite vanishes. The trick is to route the
resulting equations through β's jointly generating *all* the grades.
Hence a rank lower bound for the incoming complement arrow in the
limiting Rees comparison turns into an upper bound on the corresponding
outgoing arrow on this aperture.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Filter Rees Rees.Bracket Sleeve
open scoped Topology Ac

variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
    {x y : Pod S M} {v : Arena S M}
    {H : Heart} {K : Type}
    (B : Bourse x y H K) (p : Duo x y v) (P : High v) (R : Crown v)

/-- Unmasked repetition of identity through held rectangular poses. -/
def steady (q : Batch M.N) (a b : Seat x y) : Lots (a.bracket q) (b.bracket q) :=
  fun _ => Mat.id _ _ _

def stand (a : Seat x y) : v.m.Q.Yaw :=
  p.left.map.yaw a.a + p.right.map.yaw a.b

/-- A pose eligible to use wakes on the full window. -/
structure Spot (h : ℚ) (q : Batch M.N) (a : Seat x y) (w : Qty) (f : v.m.Q.Yaw) :
    Prop where
  valid : Open p h (a.bracket q)
  live (j : Window h) : v.head.Live (tag p (a.bracket q) j)
  cost : a.cost = w
  fee : stand p a = f


/-- Needed base equations on a limited range; geometry of yaw rays. -/
structure Step (q : Batch M.N) (sit bump : ℚ → Seat x y) (d z : ℚ) : Prop where
  pays {s t} : Room d z s → 0 ≤ t → t ≤ s →
      B.pays _ _ (steady q (sit s) (sit t))
  seq {s t} : Room d z s → 0 ≤ t → t ≤ s →
    B.base.map (steady q (sit s) (sit t)) ≫ₐ B.base.map (steady q (sit t) (sit 0)) =
      B.base.map (steady q (sit s) (sit 0))
  extra {s} : Room d z s → 0 ≤ s-d → B.pays _ _ (steady q (bump (s-d)) (sit s))
  zero {s t} : Room d z s → 0 ≤ t → t ≤ s-d →
    B.base.map (steady q (bump (s-d)) (sit s)) ≫ₐ B.base.map (steady q (sit s) (sit t)) = 0

variable [Serre.Available.{0}]

section
variable {B p P R} (vld : B.Valid p P R)
    {q : Batch M.N} {c : ℝ} {h : ℚ} {a b : Seat x y} {w : Qty}
    (src : Spool v.wheel w q c)
    (j : Window h)
include vld src

lemma Total.spot {f b}
    (ha : Spot p h q a w f)
    (tot : Total v R w j b) :
    len _ ((B.delta j).obj (a.bracket q)) = c*b :=
  ((vld.precedes j).length ⟨_,ha.valid⟩).trans (tot.due ha.valid (ha.live j) ha.cost src)


lemma level {f g} {pay : ℚ → ℝ}
    (ha : Spot p h q a w f) (hb : Spot p h q b w g)
    (wake : ∀ j, Wakes v P R w j f g (pay j))
    (base : B.pays _ _ (steady q a b)) :
    B.Earns p P h _ _ (steady q a b) ∧
      c*pay j ≤ (len _).rk ((B.delta j).map (steady q a b)) := by
  have up (i : Window h) :=
    Wakes.due ha.valid (ha.live i) (hb.live i) ha.cost hb.cost ha.fee hb.fee src (wake i)
  have earns : B.Earns p P h _ _ (steady q a b) := ⟨base,fun i => (up i).1⟩
  exact ⟨earns,(up j).2.trans (vld.rk j ha.valid hb.valid earns)⟩

end

section
variable {B p P R} (vld : B.Valid p P R) {h : ℚ}
    (j : Window h)
    {a b d : Bracket x y}
    (ha : Open p h a) (hb : Open p h b) (hd : Open p h d)
    {f : Lots a b} {g : Lots b d}
    (hf : B.Earns p P h a b f) (hg : B.Earns p P h b d g)
include vld ha hb hd hf hg

lemma split (k : K) :
    (B.base.map f ≫ₐ B.base.map g) ≫ₐ B.beta j k d =
      B.beta j k a ≫ₐ (B.delta j).map f ≫ₐ (B.delta j).map g := by
  have h₁ := vld.natural j k (a := ⟨_,ha⟩) (d := ⟨_,hb⟩) ⟨_,hf⟩
  have h₂ := vld.natural j k (a := ⟨_,hb⟩) (d := ⟨_,hd⟩) ⟨_,hg⟩
  dsimp only at h₁ h₂
  rw [Mor.seq_assoc,h₂,← Mor.seq_assoc,h₁,Mor.seq_assoc]

lemma seq_zero
    (eq : B.base.map f ≫ₐ B.base.map g = 0) :
    (B.delta j).map f ≫ₐ (B.delta j).map g = 0 := by
  apply vld.joint j ⟨_,ha⟩
  intro k
  dsimp only
  rw [← split vld j ha hb hd hf hg,eq,Mor.zero_seq,Mor.seq_zero]

lemma seq_flat
    {i : Lots a d} (hi : B.Earns p P h a d i)
    (eq : B.base.map f ≫ₐ B.base.map g = B.base.map i) :
    (B.delta j).map f ≫ₐ (B.delta j).map g = (B.delta j).map i := by
  apply vld.joint j ⟨_,ha⟩
  intro k
  dsimp only
  rw [← split vld j ha hb hd hf hg,eq]
  exact vld.natural j k (a := ⟨_,ha⟩) (d := ⟨_,hd⟩) ⟨_,hi⟩

end

variable {B p P R}
    {q : Batch M.N} {c : ℝ} {h : ℚ} {w : Qty}
    {sit bump : ℚ → Seat x y} {d z : ℚ}
    {earn : Qty → ℚ → ℚ → ℝ} {ray : ℚ → v.m.Q.Yaw} {plus : v.m.Q.Yaw}

/-- Knit on the entire reserve interval, at any interior layer. -/
theorem dance (vld : B.Valid p P R) (src : Spool v.wheel w q c)
    (pos : 0 < d) (nn : 0 ≤ z)
    (pay : Duty v P R earn ray plus d)
    (spots : ∀ {s}, Room d z s → Spot p h q (sit s) w (ray s))
    (bumps : ∀ {s}, Room d z s → Spot p h q (bump s) w (ray s + plus))
    (step : Step B q sit bump d z)
    (j : Window h) :
    (∀ {s t}, Room d z s → 0 ≤ t → t ≤ s → B.Earns p P h _ _ (steady q (sit s) (sit t))) ∧
    Knit (len _) (X := fun s => (B.delta j).obj ((sit s).bracket q))
      (fun s t => (B.delta j).map (steady q (sit s) (sit t))) d z (fun s => earn w j s * c) := by
  have rise {s t} (hs : Room d z s) (n : 0 ≤ t) (l : t ≤ s) :=
    level vld src j (pay := fun i => earn w i s)
      (spots hs) (spots ⟨n,l.trans hs.2⟩) (fun i => pay.loose w i l) (step.pays hs n l)
  have total {s} (hs : Room d z s) :=
    Total.spot vld src j (spots hs) (pay.total w j)
  have origin : Room d z 0 := ⟨le_rfl, add_nonneg nn (by positivity)⟩
  refine ⟨fun h n l => (rise h n l).1, pos, nn, ((total origin).trans (mul_comm ..)).le,
    ?_, ?_, ?_⟩
  · intro s t hs n l
    have ht : Room d z t := ⟨n,l.trans hs.2⟩
    exact seq_flat vld j (spots hs).valid (spots ht).valid (spots origin).valid
      (rise hs n l).1 (rise ht le_rfl n).1 (rise hs le_rfl hs.1).1 (step.seq hs n l)
  · intro s hs
    exact (mul_comm _ c).trans_le (rise hs le_rfl hs.1).2
  · intro s t hs n l
    have sh : s-d ≤ s := sub_le_self s pos.le
    have hb : Room d z (s-d) := ⟨n.trans l,sh.trans hs.2⟩
    have ht : Room d z t := ⟨n,l.trans hb.2⟩
    obtain ⟨e,k⟩ := level vld src j (pay := fun i => earn w i 0 - earn w i (s-d))
      (bumps hb) (spots hs) (fun i => pay.bump w i s) (step.extra hs hb.1)
    apply high_complement
      (seq_zero vld j (bumps hb).valid (spots hs).valid (spots ht).valid
        e (rise hs n (l.trans sh)).1 (step.zero hs n l))
    rw [total hs, mul_comm (earn w j _), ← mul_sub]
    exact k

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-! ## Paying an additional scalar surcharge -/

open Peak PIT Supply Wall Rees Lab AG

variable {r : Roster} {S : Shape r} {F : Face} (Q : Counter S F)

/-- The extra yaw we will use for bumps. -/
def beat (s : ℚ) : Q.Yaw := s • Q.costs.top

theorem cost_beat (s : ℚ) :
    Q.costs.cost (qr (beat Q s)) = (s : ℝ) • VDivR.scalar _ := by
  unfold beat
  rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, Q.costs.cost_top]

theorem beat_live {x} {a} (g : Q.ledger.live x a) {s : ℚ} (n : 0 ≤ s) :
    Q.ledger.live x (a + beat Q s) := by
  refine ⟨g.1,?_⟩
  change Q.Live (qr (Q.ledger.label _ _))
  have e := Q.ledger.label_add x a 0 (beat Q s)
  rw [add_zero] at e
  rw [e,map_add]
  refine Counter.Live.add_silver g.2 ?_
  rw [Counter.Silver, Counter.H_apply, Q.fee_label,cost_beat,Q.width_qr,Q.width_label,
      map_zero,map_zero,map_zero,map_smul,Q.M.cl_scalar,smul_zero,sub_zero]
  exact ⟨le_rfl, (VDivR.eff_scalar _).effective.smul (Rat.cast_nonneg.mpr n), Q.M.special.gd.weak.zero_mem⟩

variable {I : Type} {M : Machine I} {x : Pod S M}

theorem beat_margin {h w a} (g : Margin x h ⟨w,0,a⟩) {s : ℚ} (n : 0 ≤ s) :
    Margin x h ⟨w,0,a + beat x.P s⟩ :=
  beat_live x.P g n

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
