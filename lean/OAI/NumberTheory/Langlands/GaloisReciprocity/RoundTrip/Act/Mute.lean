module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tariff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Both voice channels quiet
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
open ArithmeticIntersections Packet Fwd Filter
open scoped Topology Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f} {D : Desk t}
variable (s : Act v D) {i : Probe.Index} {a g : Mat}

open Arith

section Bound
variable {R : Arith} {P : PrimePlaces R} {A B : R.Bundle} {r e : ℝ}

lemma range {x : A.Cut} (ca : Capped A r) (hx : Covers A r x e) :
    A.Rational x ∧ r * rk x - e ≤ (A.d x).toReal ∧ (A.d x).toReal ≤ r * rk x := by
  have d := Covers.lower.mp hx
  have n : A.d x ≠ ⊥ := (lt_of_lt_of_le (by generalize (_ - _ : ℝ) = z; simp) d).ne'
  have z := EReal.coe_toReal (A.d_ne_top _) n
  refine ⟨Bundle.d_ne_bot.mp n, ?_, ?_⟩
  · exact EReal.coe_le_coe_iff.mp (d.trans z.ge)
  · exact EReal.coe_le_coe_iff.mp (z.le.trans (ca x))

lemma bound [Excess R] (p : P.Valid) (ca : Capped A r) (cb : Capped B r)
    (f : Mor A.obj B.obj) {x : A.Cut} {y : B.Cut}
    (hx : Covers A r x e) (hy : Covers B r y e)
    (n : Finset Nat.Primes) (d : Nat.Primes → ℝ) :
    ∑ l ∈ n, (P.spec l).excessMap 0 (d l) A B f x y ≤ e + e := by
  have : ∀ l, (P.spec l).Good := fun _ => p.spec trivial
  have x' := range ca hx
  have y' := range cb hy
  have h := sum_weight_mul_excessMap_le
    (v := P.place) (fun _ _ => p.coprime trivial trivial)
    P.spec n (fun _ => 0) d f x'.1 y'.1
  simp only [show ∀ l, (P.place l).weight = 1 from fun _ => p.weight trivial, one_mul] at h
  apply h.trans
  let g := A.map B f
  have hg : A.Integral B g := ⟨f,rfl⟩
  have z := (hx.pair hy).exchange hg
  have e1 := (range cb (z.left ca)).2.2
  have e2 := (range ca (z.right cb)).2.2
  have k : rk (g.push x ⊔ y) + rk (x ⊓ g.pull y) = rk x + rk y :=
    R.rank_exchange g x y
  dsimp only [g] at *
  linear_combination e1 + e2 + x'.2.1 + y'.2.1 + r * k

lemma approx [R.IsDense] (x : A.Cut) (r : ℝ) {ε} (h : 0 < ε) :
    ∃ (y : A.Cut) (c : ℝ), dist x y ≤ ε ∧ Covers A r y c := by
  obtain ⟨y,m,k⟩ := Metric.mem_closure_iff.mp (A.dense x) ε h
  refine ⟨y,r*rk y - (A.d y).toReal,k.le,?_⟩
  rw [Covers.lower, sub_sub_cancel, EReal.coe_toReal (A.d_ne_top _) (Bundle.d_ne_bot.mpr m)]

end Bound

def Damped (i : Probe.Index) (X : t.Frame L) (x : D.F.pred a) (ε r : ℝ) : Prop :=
  let A := (s.b.T.array a).S X s.w
  Capped A r ∧
  ∃ y, dist (s.b.showAt.glyph x X s.w) y ≤ ε * (s.Y i).val.mass ∧
    Covers A r y (ε * s.q.beta i)

lemma noise_le [Excess v.B.R] {ε r} (h : s.Live i)
    (B : Probe.Index → t.Frame L) (u : Mor a g) (x : D.F.pred a) (y : D.F.pred g)
    (hx : s.Damped i (B i) x ε r) (hy : s.Damped i (B i) y ε r) :
    s.noise B u x y i ≤ (ε + ε) * (1 + s.gain i) := by
  let P := v.B.P
  let A := (s.b.T.array a).S (B i) s.w
  let C := (s.b.T.array g).S (B i) s.w
  let X := s.b.showAt.glyph x (B i) s.w
  let Y := s.b.showAt.glyph y (B i) s.w
  let arrow : Mor A.obj C.obj := (s.b.T.S (B i) s.w).objArrayMat u
  obtain ⟨ca,X',dx,px⟩ := hx
  obtain ⟨cc,Y',dy,py⟩ := hy
  let e p := (P.spec p).excessMap 0 (s.depth i p) A C arrow X' Y'
  have vp := s.b.valid.places
  have fee : s.sum i e ≤ ε+ε := by
    refine (div_le_iff₀ (s.q.beta_pos i)).mpr ?_
    rw [add_mul]
    exact bound vp ca cc arrow px py _ _
  rw [mul_comm, add_mul, one_mul]
  refine le_trans ?_ (add_le_add_left fee _)
  rw [gain, ← s.mul, ← s.add]
  refine s.mono _ (fun p _ => ?_)
  have : (P.spec p).Good := vp.spec trivial
  refine ((P.spec p).excessMap_le _ _ A C arrow X X' Y Y').trans ?_
  rw [width,sub_zero,max_eq_left (h.pos p).le]
  refine add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (add_le_add dx dy) (h.pos p).le).trans ?_)
  unfold scale
  exact le_of_eq (by ring)

def Muffle (B : Probe.Index → t.Frame L) (r : Probe.Index → ℝ) :=
  ∀ {a} (x : D.F.pred a) (ε : ℝ), 0 < ε →
    ∀ᶠ i in s.q.flt, s.Damped i (B i) x ε (r i)

lemma mute [Excess v.B.R] {B r} (h : s.Muffle B r) : s.Quiet B := by
  intro a g u x y
  rw [tendsto_order]
  refine ⟨fun _ z => Eventually.of_forall (fun i => lt_of_lt_of_le z ?_), ?_⟩
  · rw [← s.sum_zero i]
    exact s.mono i fun _ _ => s.b.noise_nonneg ..
  intro δ hδ
  let ε := (δ / 4) / (1 + s.μ)
  have m : 0 < 1 + s.μ := add_pos one_pos s.X.val.mass_pos
  have pos : 0 < ε := div_pos (by positivity) m
  have k : (ε + ε) * (1 + s.μ) < δ := by
    unfold ε
    rw [add_mul, div_mul_cancel₀ _ m.ne']
    linarith
  have e := ((s.gain_lim.const_add 1).const_mul (ε+ε)).eventually (gt_mem_nhds k)
  filter_upwards [e,h x ε pos,h y ε pos,s.live] with i le a c l
  exact (s.noise_le l _ _ _ _ a c).trans_lt le

variable [FitKit]

lemma muffle_low [ETape.DepthAPI] :
    s.Muffle (fun _ => s.X) (fun _ => Glyph.shift s.X.val) := by
  intro a x ε hp
  let H := FitKit.array v.B s.b.T s.b.valid a
  refine s.fast.eventually (Eventually.of_forall (fun k => ?_))
  obtain ⟨y,c,d,p⟩ := approx (s.b.showAt.glyph x s.X s.w) (Glyph.shift s.X.val)
    (mul_pos hp (s.q.ref k).mass_pos)
  filter_upwards [(s.q.beta_atTop k).eventually (eventually_ge_atTop (c / ε))] with n le
  refine ⟨H.capped _ (dial_pos s.X).le,y,?_,p.mono ((div_le_iff₀' hp).mp le)⟩
  rw [show (s.Y (k,n)).val.mass = _ from s.q.mass_eq (k,n)]
  exact d

lemma muffle_high [AcousticAPI] :
    s.Muffle s.Y (fun i => Concert.bias (s.Y i).val s.w) := by
  intro a x ε hp
  rcases (FitKit.array v.B s.b.T s.b.valid a).cases with h | h
  · have k := AcousticAPI.noise h (t := t) (dial_pos s.X)
    exact Probe.eventually ((k.quiet s.fast (tone s.b x) ε hp).mono
      fun _ h => Eventually.of_forall (fun n => ⟨k.cap _,h n⟩))
  · refine Eventually.of_forall (fun i => ⟨?_,⊥,?_,Covers.bot.mono
      (mul_pos hp (s.q.beta_pos _)).le⟩)
    · intro z
      rw [show z = ⊥ from (h.slotG _ _).onlyCut, Sb.rk_bot,
        Bundle.d_bot, mul_zero, EReal.coe_zero]
    · rw [dist_eq_zero.mpr (h.slotG _ _).onlyCut]
      exact (mul_pos hp (s.Y i).val.mass_pos).le

public theorem quiet_channels [AcousticAPI] [ETape.DepthAPI] [Excess v.B.R] :
    s.Quiet (fun _ => s.X) ∧ s.Quiet s.Y :=
  ⟨s.mute s.muffle_low, s.mute s.muffle_high⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
