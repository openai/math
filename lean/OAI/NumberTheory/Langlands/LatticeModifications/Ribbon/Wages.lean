module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Road
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Tolls
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Earnings

/-!
# Payment on a Salary window

Implements Fare.WageAPI with no additional assumptions.
Outline: Edge gives a loss estimate along Shelf prices. Salary supplies
the exact window length, with total-cost annihilation by the depth
scalar, so Window estimates turn into ν-costs (`plateQuote`).
Apply to Picker month's authentic plates via the aperture and
label agreements. Pay identity wages via Earnings: pose rules
apply at singleton Leaf, let us use penny slips to infer passage
and rank limits; the Spectrum summability passes the uniform
lower bound through the mask sum.

## Salary slicing along the edge

Here we give the key estimate on fees. The total window
`S(a)/S(a+W)` has price `W*gross`. Suppose a tail of cost
`gross−s` covers the slanted part `b<a` (even if only up to
small price tolerance). On each thin strip `[u,u+h]` away from
the top `W`, the subobject `S(a+u) ∩ S(b+W)`, modulo `S(a+u+h)`,
has price at most the thin surcharge from that tail, at most
`h(gross−s+o(1))`. Summing the strips proves that the
loss of imposing `b+W` from `S(a)` is at least `W*s`.
 -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Pillar Filter

variable {I : Type} {U : UFrame I} {H : I → Studio} {X : Wire H} {c : Cash U}
variable {σ : Type} {O : Orchard σ} {x : σ → ℝ} {a b : O.Fee} {s : ℝ}


/-- If imposing d after T on each strip costs at most h*(r+ε). -/
private lemma row {Y : Yard} {z : Y.Shape} {S : Shelf H Y X}
    (book : OpenBook Y c z S) {t p d f : Y.Fee}
    (ht : Y.tick z t) (hd : Y.tick z d) (hf : Y.tick z f)
    (cov : ∀ i, d i ≤ t i ∨ d i ≤ f i) :
    c.gap (S t ⊓ S p) (S t ⊓ S d) ≤ c.gap (S p) (S f) := by
  let R := fun j : Fin 2 => if j = 0 then t else f
  have hcover := book.cover (a := R) (by decide)
    (fun j => by unfold R; split <;> assumption) hd
    (fun i => (cov i).elim (fun ht => ⟨0,ht⟩) (fun hf => ⟨1,hf⟩))
  calc
    _ ≤ c.gap (S t ⊓ S p) (S t) + c.gap (S t ⊓ S p) (S d) :=
      c.gap_inf_le _ _ _
    _ = c.gap (S t ⊓ S p) (S d) := by rw [c.gap_eq_zero inf_le_left, zero_add]
    _ ≤ _ := by
      apply (c.rows hcover _).trans
      simp only [Fin.sum_univ_two, R, ite_true, ite_false, show (1 : Fin 2) ≠ 0 by decide]
      rw [c.gap_eq_zero inf_le_left, zero_add]
      exact c.gap_mono inf_le_right le_rfl


private lemma rows {Y : Yard} {z : Y.Shape} {S : Shelf H Y X}
    (book : OpenBook Y c z S) {t : Y.Fee} (M : ℕ) (r : ℝ)
    (p : ℕ → Y.Fee) (ht : Y.tick z t)
    (paid : ∀ k < M, Y.tick z (p (k+1)))
    (steps : ∀ k < M, ∃ f, Y.tick z f ∧ (∀ i, p (k+1) i ≤ t i ∨ p (k+1) i ≤ f i) ∧
      c.gap (S (p k)) (S f) ≤ U.std r) :
    c.gap (S (p 0)) (S (p M)) ≤
      c.gap (S (p 0)) (S t) + U.std ((M : ℝ) * r) := by
  have aux (k) (hk : k ≤ M) : c.gap (S (p 0)) (S t ⊓ S (p k)) ≤
      c.gap (S (p 0)) (S t) + U.std ((k : ℝ) * r) := by
    induction k with
    | zero =>
      apply (c.gap_inf_le _ _ _).trans
      rw [Nat.cast_zero, zero_mul, U.std_zero, c.gap_self]
    | succ k ih =>
      obtain ⟨f,hf,hcov,h⟩ := steps k hk
      have hstep := (row book (p := p k) ht (paid k hk) hf hcov).trans h
      apply (c.gap_triangle _ _ _).trans
      apply (add_le_add (ih (by omega)) hstep).trans
      rw [Nat.cast_succ, add_mul, one_mul, U.std_add, add_assoc]
  exact (c.gap_mono le_rfl inf_le_right).trans (aux _ le_rfl)


private lemma away {W} (ws : 0 < W)
    {S : Shelf H (O.native.yard ⊤ ⊤) X}
    (book : OpenBook _ c x S)
    (sound : O.Sound) (ha : O.Live x a) (hb : O.Valid b)
    (edge : Edge O x a b s)
    (δ : ℝ) (d0 : 0 < δ) (dW : δ < W) :
    c.min ((W-δ)*(s-δ)) (loss H _ S a (addC b W)) := by
  let Y := O.native.yard ⊤ ⊤
  let t := addC b W
  have ht : Y.tick x t := (hb.shift sound ws.le).tick sound ha.wide
  obtain ⟨F,tail,cov⟩ := edge δ d0
  let V := W-δ
  have v : 0 < V := sub_pos.2 dW
  have room : Y.Room x a V :=
    ha.room sound _ _ (sound.bounded (ha.shift sound v.le).mem)
  have e := book.tail (F := F) v room tail δ d0
  obtain ⟨M,pos,serve⟩ := ((eventually_gt_atTop (0:ℕ)).and e).exists
  let h := V/(M:ℝ)
  have mp : 0 < (M:ℝ) := Nat.cast_pos.2 pos
  have mh : (M:ℝ)*h=V := mul_div_cancel₀ _ mp.ne'
  have h0 : 0 < h := div_pos v mp
  let p (k : ℕ) := addC a (k*h)
  let r := h*(O.gross x - s + δ)
  have rows' : c.gap (S (p 0)) (S (p M)) ≤
      c.gap (S (p 0)) (S t) + U.std ((M:ℝ)*r) := by
    apply rows book M r p ht
    · intro k _
      have hk : 0 ≤ (((k+1 : ℕ):ℝ)*h) :=
        mul_nonneg (Nat.cast_nonneg _) h0.le
      exact (ha.shift sound hk).tick sound
    intro k hk
    obtain ⟨hpay,hgap⟩ := serve k hk
    refine ⟨p k + h • F,hpay,?_,hgap⟩
    have hw : ((k+1:ℕ):ℝ)*h ≤ V := by
      rw [← mh]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) h0.le
    intro i
    by_cases ha : b i + δ < a i
    · right
      change a i + ((k+1:ℕ):ℝ)*h ≤ a i + (k:ℝ)*h + h*F i
      rw [cov _ ha, Nat.cast_succ]
      linarith
    · left
      change a i + ((k+1:ℕ):ℝ)*h ≤ b i + W
      dsimp [V] at hw
      linarith
  have rp : p 0 = a := by funext i; simp [p, addC]
  have last : p M = addC a V := by unfold p; rw [mh]
  have gap : c.gap (S a) (S (addC a V)) = U.std (V * O.gross x) :=
    book.strip v (Yard.seed room v)
  erw [rp,last,gap] at rows'
  have alg : V * O.gross x = (W-δ)*(s-δ) + (M:ℝ)*r := by
    rw [show (M:ℝ)*r = V*(O.gross x - s + δ) by rw [← mh, mul_assoc]]
    unfold V
    ring
  rw [alg,U.std_add] at rows'
  erw [c.min_iff,c.exch_loss]
  exact le_of_add_le_add_right rows'


open scoped Topology

lemma Edge.loss {W} (ws : 0 < W)
    {S : Shelf H (O.native.yard ⊤ ⊤) X}
    (book : Shelved H _ c x S)
    (sound : O.Sound) (ha : O.Live x a) (hb : O.Valid b)
    (edge : Edge O x a b s) :
    c.min (W*s) (loss H _ S a (addC b W)) := by
  erw [book_iff] at book
  intro ε e
  have near : Tendsto (fun δ : ℝ => (W-δ)*(s-δ)) (𝓝[>] 0) (𝓝 (W*s)) := by
    have t : Tendsto (fun δ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_zero] using ((tendsto_const_nhds (x := W)).sub t).mul
      ((tendsto_const_nhds (x := s)).sub t)
  have high : ∀ᶠ δ : ℝ in 𝓝[>] 0, W*s - ε/2 < (W-δ)*(s-δ) :=
    near.eventually (eventually_gt_nhds (sub_lt_self _ (half_pos e)))
  obtain ⟨δ,d,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ws)).and high).exists
  have low := away ws book sound ha hb edge δ d.1 d.2 _ (half_pos e)
  exact low.mono fun i ih => by dsimp only at *; linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-!
# Lower quote across an edge

The ν-quote across a (weak) edge at an ordinary post is at least what
the edge promises. The price estimate applies to lengths; as for a
single plate we must then subtract τ times the top, but since even
imposing this edge costs nothing on τ of the top we are done.
 -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Pillar Filter PIT Supply
open scoped Ac Topology

variable {I σ : Type} {s : Station I} {M : Machine I} {p : Lamps M}
  {O : Orchard σ} {H : Type} [AddCommGroup H] {q : Annual s p O H}
  {A : I → Tokens} {m : I → Marker}

private lemma lower_sub {f g : I → ℝ} {a : ℝ} {U : Filter I}
    (h : Lower U f a) (k : Tendsto g U (𝓝 0)) :
    Lower U (fun i => f i - g i) a := by
  intro b hb
  obtain ⟨c,hb,hc⟩ := exists_between hb
  filter_upwards [h c hc, k.eventually (eventually_le_nhds (sub_pos.2 hb))] with i hi hk
  exact le_sub_comm.2 (hk.trans (sub_le_sub_right hi b))

private lemma cash_min (v : q.Valid) {r} {f}
    (h : (q.cash m).min r f) :
    Lower s.U.f (fun i => (p i).factor * f i / s.unit m i) (q.rate * r) := by
  have l : Lower s.U.f (fun i => f i / (q.cash m).unit i) r :=
    fun _ hb => (h _ (sub_pos.2 hb)).mono fun i hi => by linarith
  refine (l.scale tendsto_const_nhds (.of_forall fun _ => v.rate.le)).congr
    (Eventually.of_forall fun i => ?_)

  dsimp only
  rw [Annual.cash_eq v]
  have := v.rate
  have := (p i).pos
  have := pay_station_pos s m i
  field_simp

private lemma residual (v : q.Valid) {P Q : Plate p} {r}
    (h : (q.cash m).min r
      (fun i => @drop (q.shop i) _ (P.cut i (A i)) (Q.cut i (A i))))
    (k : q.Goes A m (P.push p.τ) Q) :
    Lower s.U.f (plateQuote s P Q A m) (q.rate * r) := by
  have t := Annual.cash_rebase v k
  rw [mul_zero] at t
  refine (lower_sub (cash_min v h) t).congr (Eventually.of_forall fun i => ?_)
  unfold plateQuote
  dsimp only
  erw [drop_defect,drop_defect,blur_defect,← sub_div,← mul_sub]
  rfl

private lemma goes_trans {P Q R : Plate p}
    (h : q.Goes A m P Q) (k : q.Goes A m Q R) :
    q.Goes A m P R := by
  let g (P : Plate p) : Stock q.shop (q.wire A) := fun i => P.cut i (A i)
  have e (P Q : Plate p) : q.Goes A m P Q ↔ (q.cash m).gap (g P) (g Q) = 0 := by
    unfold Annual.Goes Annual.Incl
    rw [Cash.pays_iff, s.U.std_zero, ← Cash.exch_drop]
  rw [e] at h k ⊢
  refine le_antisymm (((q.cash m).gap_triangle _ (g Q) _).trans ?_) (Cash.gap_nonneg _ _ _)
  rw [h,k,add_zero]

/-- Edge lower rank quote at an ordinary post. -/
lemma Edge.quote (u : q.Ready) {h} (post : q.Post h A m)
    {a b : O.Fee} {r : ℝ}
    (ha : O.Live (q.z h A) a) (hb : O.Valid b) (le : b ≤ a)
    (edge : Edge O (q.z h A) a b r) :
    Lower s.U.f (plateQuote s (q.plate h a) (q.lo h b) A m) (q.rate * (q.W*r)) := by
  have stock := u.stock _ _ _ post
  refine residual u.toValid ?_ ?_
  · have z := edge.loss u.window stock.shelf u.sound ha hb
    exact z
  refine goes_trans (stock.kill a ha.valid) ?_
  exact u.award post (hb.shift u.sound u.window.le) (ha.valid.shift u.sound u.window.le)
    (fun i => add_le_add_left (le i) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-!
# Monthly quote
 -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Lab Pillar Filter
open scoped Topology

variable {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}
variable {a : Arena.Month P k} {w : Qty} {j : ℚ} {f g : v.m.Q.Yaw}
  {A : v.Years → Tokens} {m : v.Years → Marker}

def aperture (v : Arena S B) (j : ℚ) := (Sway.const v.U j).drift

lemma beam.live (ha : a.Valid) (h : beam v w j f) :
    a.O.Live (pigment a w j) (a.fee f) := by
  have eq : a.price.width (form v w j f) = pigment a w j := by
    rw [Orchard.Prices.width_eq,width_form]
    rfl
  have w : a.price.Wide (form v w j f) := by
    rw [Orchard.Prices.Wide,eq]
    exact ha.wide h.1
  rw [← eq]
  exact ha.tiler.toGood.live (a.price.of_silver w h.2)

private lemma color_limit (ha : a.Valid) (mark : OrdMark v.st w A m) :
    a.q.z (aperture v j) A = pigment a w j := by
  have eq : v.wide.temper (fun y => (A y).width) = v.st.here w :=
    (Station.attained_of_approaches (s := v.st) (mark.width.to_approach rfl)).temper_eq
  rw [Annual.z,eq,ha.shape,aperture,Sway.limit_drift,Sway.limit_const]
  rfl

private lemma real_post (ha : a.Valid) (mark : OrdMark v.st w A m)
    (hw : wide v w j) : a.q.Post (aperture v j) A m where
  ok := by
    rw [Annual.VQual,ha.active,color_limit ha mark,aperture,Sway.limit_drift,Sway.limit_const]
    exact ⟨Rat.cast_pos.2 hw.pos,ha.wide hw⟩
  mark := ⟨w,⟨⟨mark.white,Near.from_approach (mark.width.to_approach rfl) zero_le_one,
      mark.allowed,mark.marked,mark.gate,mark.trim⟩,mark.plain⟩⟩

lemma Full.quote {b} (ha : a.Valid) (full : Full a w j b)
    (h : beam v w j f) (mark : OrdMark v.st w A m) :
    Tendsto (plateQuote v.st (P.cut k (aperture v j) f false)
      (P.cut k (aperture v j) f true) A m) v.st.U.f (𝓝 b) := by
  have live := h.live ha
  rw [← color_limit ha mark] at live
  have eq := (ha.ready.reports (real_post ha mark h.1)).quote _ live
  rw [Annual.income,color_limit ha mark,full h.1] at eq
  rw [← ha.high,← ha.low]
  exact eq

lemma Fare.quote {d} (ha : a.Valid) (fare : Fare a w j f g d)
    (h : beam v w j f) (k' : beam v w j g) (mark : OrdMark v.st w A m) :
    Lower v.st.U.f (plateQuote v.st (P.cut k (aperture v j) f false)
      (P.cut k (aperture v j) g true) A m) d := by
  have live := h.live ha
  obtain ⟨le,s,eq,edge⟩ := fare h k'
  rw [← color_limit ha mark] at live edge
  rw [← eq,← ha.high,← ha.low]
  exact edge.quote ha.ready (real_post ha mark h.1) live (k'.live ha).valid le

lemma Fare.pass {d} (ha : a.Valid) (fare : Fare a w j f g d)
    (h : beam v w j f) (k' : beam v w j g) (mark : OrdMark v.st w A m) (b) :
    Tendsto (plateQuote v.st (P.cut k (aperture v j) f b)
      (P.cut k (aperture v j) g b) A m) v.st.U.f (𝓝 0) := by
  have ff := (h.live ha).valid
  have gg := (k'.live ha).valid
  have le := (fare h k').1
  have anti := (ha.ready.reports (real_post ha mark h.1)).anti
  cases b
  · rw [← ha.high,← ha.high]
    exact anti _ _ gg ff le
  · rw [← ha.low,← ha.low]
    exact anti _ _ (gg.shift ha.ready.sound ha.ready.window.le)
      (ff.shift ha.ready.sound ha.ready.window.le)
      (fun i => add_le_add_left (le i) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

/-! Sector payment theorem from a topper Appointment. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Lab Filter
open scoped Topology Ac

variable {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {a : Arena.Appointment P} {w : Qty} {j : ℚ}
  {e : Entry v.Years v.Yaw}

private lemma beam_pose (g : v.m.Good) (h : Pose v w j e) : beam v w j e.yaw.2 := by
  have k := h.live.2
  rw [h.width,h.aperture,Sway.limit_const] at k
  refine ⟨?_,g.silver k⟩
  rw [wide,← width_form v _ _ e.yaw.2]
  exact (g.wide k).1

private lemma coupon (P : v.Envelope L) (h : Pose v w j e) (k b) :
    coinPlate (P.office k) e b = P.cut k (aperture v j) e.yaw.2 b := by
  rw [aperture,← h.aperture]
  rfl

variable {m : ℝ}

private lemma area (u : Area P m) : Tendsto P.spectrum.totalWeight v.st.U.f (𝓝 m) :=
  u.comp (UFrame.prodFst _ _).tendsto

private lemma rules (hp : P.Polish) (h : Pose v w j e) {q} (s : Swarm v.st w q) :
    P.spectrum.Rules Arena.Envelope.selection v.st ⟨q,e⟩ :=
  hp.rules ⟨h.width ▸ s,h.live⟩

variable [Serre.Available.{0}]

private lemma wages (hp : P.Polish) (g : v.m.Good) (ha : ∀ k, (a.month k).Valid) (u : Area P m) :
    Wages a m where
  total := by
    rintro w j b full _ t ⟨s,A,n,E,rfl,mark,lim⟩ e h
    have post : Post v.st w A n E t := ⟨mark, lim⟩
    have he := rules hp h s
    rw [mul_left_comm]
    refine he.len_reader (fun k => ?_) (area u)
    apply len_post post (he.individual k) (hp.pickLaws k).full
    rw [coupon P h,coupon P h]
    exact (full k).quote (ha k) (beam_pose g h) mark
  wakes := by
    rintro w j _ _ d fare _ t ⟨s,A,n,E,rfl,mark,lim⟩ e e' h h' rfl rfl
    have post : Post v.st w A n E t := ⟨mark, lim⟩
    have he := rules hp h s
    have he' := rules hp h' s
    have pay (k) :
        ((P.office k).lease v.st).pass false ⟨.word A E,e⟩ ⟨.word A E,e'⟩ (MX.id _ _) ∧
        t*d ≤ earnings ((P.office k).reader v.st.U) (.word A E) e e' := by
      apply pass_post post (he.individual k) (he'.individual k) (hp.pickLaws k).full
      · intro x
        rw [coupon P h,coupon P h']
        exact (fare k).pass (ha k) (beam_pose g h) (beam_pose g h') mark x
      · rw [coupon P h,coupon P h']
        exact (fare k).quote (ha k) (beam_pose g h) (beam_pose g h') mark
    refine ⟨fun k => (pay k).1,?_⟩
    rw [mul_left_comm]
    exact earnings_lower he he' (fun k => (pay k).1) (fun k => (pay k).2) (area u)

public theorem wageAPI : WageAPI := ⟨wages⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
