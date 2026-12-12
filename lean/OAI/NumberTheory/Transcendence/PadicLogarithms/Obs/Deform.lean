module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Slopes
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Packet
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Deformation to compressed models

As in P5 price:saving, put the slope on the chord. A line's
position goes on the rail. To let a rail gate read the line,
use that two consecutive positions determine it. But the
slope so obtained could be inconsistent with the one actually
traveling on the chord. Penalize disagreement quadratically.
This gives a deformation, at parameter zero recovering the
correct action, at nonzero parameter staying cheap. Indeed the
penalty can be implemented without any extra communication:
a gauge change at each timestep suffices, plus factors local
to the rail gates. The rank-correction terms have enough
freedom to cancel the gauges exactly.

Thus we put every compressed model in a cheap packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Tensor Dual Format

variable {f : Format}

namespace Box

/-- Parameters with corrections factored out. -/
structure Script (b : Box f) where
  L : b.State → f.End → ℂ
  R : f.End → b.State → ℂ
  B : Fin f.n → Bit → Fin b.a → Matrix (Fin b.h) (Fin b.h) ℂ
  V : Fin f.n → b.path.J → Bit → b.State → ℂ
  W : Fin f.n → b.path.J → b.State → ℂ

variable {b : Box f}

namespace Script

variable (d : b.Script)

def gate (j : Fin f.n) (z : Bit) (y x : b.State) :=
  block b (d.B j z) y x + ∑ k, d.V j k z y * d.W j k x

def exec : f.Entry → ℂ :=
  chain (Matrix.of d.L) (Matrix.of d.R) (fun j z => Matrix.of (d.gate j z))

theorem of_compressed {Z : f.Entry → ℂ} (h : Compressed Z) :
    ∃ (b : Box f) (d : b.Script), Z = d.exec := by
  obtain ⟨b,L,R,B,E,hE,rfl⟩ := h
  choose v w hw using fun j z =>
    (MatrixApprox.rank_le_iff_factor (p := Fin b.r) (E j z)).mp (by
      rw [Fintype.card_fin]
      exact Nat.le_floor (hE j z))
  let d : b.Script :=
    { L := L
      R := R
      B := B
      V := fun j k z y => if k.1 = z then v j k.1 y k.2 else 0
      W := fun j k x => w j k.1 k.2 x }
  refine ⟨b,d,?_⟩
  have hg (j z) : Matrix.of (d.gate j z) = block b (B j z) + E j z := by
    rw [← hw]
    ext y x
    simp [gate, d, Matrix.mul_apply]
    change (∑ k : Bit × Fin b.r, if k.1 = z then v j k.1 y k.2 * w j k.1 k.2 x else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  simp only [exec, hg]
  rfl

open scoped Classical

def pad {X Y : Type} (e : X ↪ Y) (g : X → ℂ) :=
  Function.extend e g (fun _ => 0)

lemma pad_image {X Y : Type} (e : X ↪ Y) (g : X → ℂ) (x : X) :
    pad e g (e x) = g x := e.injective.extend_apply ..

lemma pad_zero {X Y : Type} (e : X ↪ Y) (g : X → ℂ) {y : Y} (h : y ∉ Set.range e) :
    pad e g y = 0 := Function.extend_apply' _ _ _ h

def deck : b.path.Data ℂ where
  L x i := pad (b.enc 0) (fun s => d.L s i) x
  R' i := pad (b.enc (Fin.last _)) (d.R i)
  B j z y x := pad (b.edge j) (fun a => d.B j z a y.2 x.2) (y.1, x.1)
  V j k z := pad (b.enc j.succ) (d.V j k z)
  W j k := pad (b.enc j.castSucc) (d.W j k)

def velocity (y x : b.path.A) : ℤ := y.1.val - (x.1.val : ℤ)

def lead (q : ℂ) (j : Fin f.n) (z : Bit) (y x : b.path.S) :=
  d.deck.main j z y x * q ^ ((velocity y.2 x.2 - x.1.1.val)^2).toNat

def gateQ (q : ℂ) (j : Fin f.n) (z : Bit) (y x : b.path.S) :=
  d.lead q j z y x + ∑ k, d.deck.V j k z y * d.deck.W j k x

def curve (q : ℂ) (w : f.Entry) :=
  ∑ s : f.Times → b.path.S, d.deck.L (s 0) w.1 * d.deck.R' w.2.1 (s (Fin.last _)) *
    ∏ j, d.gateQ q j (w.2.2 j) (s j.succ) (s j.castSucc)

lemma continuous_curve : Continuous d.curve := by
  unfold curve gateQ lead
  fun_prop

/-! ### At zero -/

lemma support {j : Fin f.n} {z : Bit} {y x : b.path.S}
    (h : d.lead 0 j z y x ≠ 0) :
    ∃ v u : b.State, b.enc j.succ v = y ∧ b.enc j.castSucc u = x ∧ v.1 = u.1 := by
  rw [lead, mul_ne_zero_iff, Chord.Data.main] at h
  split at h
  · rename_i hc
    have hp : (y.2.1, x.2.1) ∈ Set.range (b.edge j) := by
      by_contra h'
      exact h.1 (pad_zero _ (fun a => d.B j z a y.2.2 x.2.2) h')
    have hv : velocity y.2 x.2 = x.1.1.val := by
      by_contra g
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr g)
      exact h.2 (zero_pow (by omega))
    obtain ⟨a,ha⟩ := hp
    change (b.point j.succ a,b.point j.castSucc a) = _ at ha
    simp only [Prod.mk.injEq] at ha
    rw [velocity, ← ha.1, ← ha.2, b.step] at hv
    have hs : b.slope a = x.1.1 := Fin.ext (by exact_mod_cast hv)
    refine ⟨((a,x.1.2),y.2.2), ((a,x.1.2),x.2.2), ?_, ?_, rfl⟩
    · refine Prod.ext ?_ (Prod.ext ha.1 rfl)
      rw [hc]
      exact Prod.ext hs rfl
    · exact Prod.ext (Prod.ext hs rfl) (Prod.ext ha.2 rfl)
  · exact (h.1 rfl).elim

lemma lead_image (j : Fin f.n) (z : Bit) (v u : b.State) :
    d.lead 0 j z (b.enc j.succ v) (b.enc j.castSucc u) = block b (d.B j z) v u := by
  rw [block, Matrix.of_apply]
  split
  · rcases v with ⟨v,k⟩
    rcases u with ⟨⟨a,i⟩,l⟩
    rename_i h
    change v = (a,i) at h
    subst v
    rw [lead, Chord.Data.main, ite_eq_left (by rfl)]
    change pad (b.edge j) (fun r => d.B j z r k l) (b.edge j a) *
      (0:ℂ)^(((↑(b.point j.succ a).val - ↑(b.point j.castSucc a).val) -
        ↑(b.slope a).val : ℤ)^2).toNat = d.B j z a k l
    rw [pad_image, b.step]
    simp
  · rename_i h
    by_contra g
    obtain ⟨v',u',hy,hx,e⟩ := d.support g
    rw [← (b.enc _).injective hy, ← (b.enc _).injective hx] at h
    exact h e

lemma gateQ_zero {j : Fin f.n} (z : Bit) {y : b.path.S}
    (h : y ∉ Set.range (b.enc j.succ)) (x : b.path.S) :
    d.gateQ 0 j z y x = 0 := by
  have e : d.lead 0 j z y x = 0 := by
    by_contra g
    obtain ⟨v,_,hv,_⟩ := d.support g
    exact h ⟨v,hv⟩
  rw [gateQ,e,zero_add]
  simp [deck, pad_zero _ _ h]

lemma zero : d.exec = d.curve 0 := by
  funext w
  let fwd (s : f.Times → b.State) := fun t => b.enc t (s t)
  have inj : Function.Injective fwd :=
    fun _ _ h => funext fun t => (b.enc t).injective (congrFun h t)
  rw [exec, chain, curve]
  refine Fintype.sum_of_injective fwd inj _ _ ?_ ?_
  · intro r hr
    have g : ∃ t, r t ∉ Set.range (b.enc t) := by
      by_contra! h
      choose s hs using h
      exact hr ⟨s,funext hs⟩
    obtain ⟨t,ht⟩ := g
    cases t using Fin.cases with
    | zero =>
      have : d.deck.L (r 0) w.1 = 0 := pad_zero _ (fun s => d.L s w.1) ht
      rw [this,zero_mul,zero_mul]
    | succ j =>
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (d.gateQ_zero _ ht _), mul_zero]
  · intro s
    simp [gate, gateQ, fwd, lead_image, deck, pad_image]

/-! ### Away from zero -/

def gauge (t : f.Times) (x : b.path.S) : ℤ :=
  -2 * x.1.1.val * x.2.1.val + t.val * (x.1.1.val : ℤ)^2

def twist (q : ℂ) : b.path.Data ℂ where
  L x i := d.deck.L x i * q ^ (-gauge 0 x)
  R' i x := d.deck.R' i x * q ^ gauge (Fin.last _) x
  B j z y x := d.deck.B j z y x * q ^ (velocity y x ^ 2)
  V j k z y := d.deck.V j k z y * q ^ (-gauge j.succ y)
  W j k x := d.deck.W j k x * q ^ gauge j.castSucc x

variable {q : ℂ}

lemma main_twist (hq : q ≠ 0) (j : Fin f.n) (z : Bit) (y x : b.path.S) :
    (d.twist q).main j z y x =
      d.lead q j z y x * q ^ (gauge j.castSucc x - gauge j.succ y) := by
  rw [lead, Chord.Data.main, Chord.Data.main]
  split
  · rename_i hc
    simp only [twist]
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg _), ← zpow_add₀ hq]
    congr 2
    unfold velocity gauge
    rw [hc]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add_one]
    ring
  · simp

lemma gate_twist (hq : q ≠ 0) (j : Fin f.n) (z : Bit) (y x : b.path.S) :
    (d.twist q).gate j z y x =
      d.gateQ q j z y x * q ^ (gauge j.castSucc x - gauge j.succ y) := by
  rw [Chord.Data.gate, gateQ, add_mul, main_twist d hq, Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [twist]
  rw [sub_eq_add_neg, zpow_add₀ hq]
  ring

lemma telescoping (hq : q ≠ 0) (g : f.Times → ℤ) :
    ∏ j : Fin f.n, q ^ (g j.castSucc - g j.succ) = q ^ (g 0 - g (Fin.last _)) := by
  simp_rw [zpow_sub₀ hq]
  rw [Finset.prod_div_distrib, div_eq_div_iff]
  · exact (Fin.prod_univ_castSucc (fun i => q ^ g i)).symm.trans
      (Fin.prod_univ_succ _)
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ hq
  · exact zpow_ne_zero _ hq

lemma curve_twist (hq : q ≠ 0) : d.curve q = (d.twist q).out := by
  funext w
  rw [curve, Chord.Data.out]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [d.gate_twist hq]
  rw [Finset.prod_mul_distrib, telescoping hq (fun i => gauge i (s i))]
  simp only [twist, zpow_neg, zpow_sub₀ hq]
  field_simp

open Filter Topology in
lemma exec_packet (big : f.Big) :
    d.exec ∈ packet f.layout (f.u ^ 3) f.price := by
  rw [d.zero]
  refine (isClosed_packet ..).mem_of_tendsto
    ((d.continuous_curve.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [d.curve_twist hq]
  exact (d.twist q).mem_packet big

end Script
end Box

theorem Compressed.packet_mem (big : f.Big) {Z : f.Entry → ℂ} (h : Compressed Z) :
    Z ∈ packet f.layout (f.u ^ 3) f.price := by
  obtain ⟨_, d, rfl⟩ := Box.Script.of_compressed h
  exact d.exec_packet big

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
