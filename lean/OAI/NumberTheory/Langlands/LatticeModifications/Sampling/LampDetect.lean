module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast.Radiate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TracksDisk.SieveDetect
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ZoomLimit
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG

/-! # A detector on a cast shell -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

namespace InRoot

variable {K : Type} [NontriviallyNormedField K] {d : ℕ}

lemma scale (a : K) (g : InRoot d K) :
    ∃ h : InRoot d K, ∀ x, h.val x = a * g.val x :=
  ⟨Polynomial.C (MvPolynomial.C a) * g,fun x => by simp [val,fiber]⟩

end InRoot

lemma bulb_pos {G : Wall.Ground} {σ ρ : Type} {D : Bulb.Raw G σ ρ} (p : Bulb.Relay D) :
    0 < p.q :=
  pow_pos (Fact.out : G.p.Prime).pos _

namespace Cast
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}
variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

lemma tracks (w : Vec d ℝ) (α : unitBall F.K) (ha : 0 < ‖α‖) (hi : ‖α‖ < 1)
    (bound : ∀ n, c.deck.Has n → ∀ i, ‖a.dial n i‖ ≤ ‖α‖) :
    TracksDisk (fun s z z' => W.near s (a.p.site z) (a.p.site z'))
      a.dial α l.relay.q c.deck w b := by
  refine ⟨?_,?_,fun n m hn hm h =>
    (a.follow hn.1 (a.good hm.1).1 h).2 m hm.1 rfl⟩
  swap
  · intro n z hn h
    have wz : World.Wide (α • z) :=
      fun i => (norm_mul_le α (z i)).trans_lt
        ((mul_le_of_le_one_right ha.le (z i).property).trans_lt hi)
    obtain ⟨⟨p,hp,e⟩,g⟩ := a.follow hn.1 wz h
    exact ⟨p,⟨hp,(g p hp e).height.symm.trans hn.2⟩,e⟩
  intro i
  let k := (Lantern.finger a.τ i : F.K)
  let A := (α : F.K)
  change 0 < ‖A‖ at ha
  obtain ⟨u,e⟩ := IsAlgClosed.exists_pow_nat_eq (k/A) (bulb_pos l.relay)
  obtain ⟨g,h,T⟩ := a.shines.rat a.τ i
  obtain ⟨j,jg⟩ := g.scale u
  refine ⟨j,h,fun n hn => ?_⟩
  obtain ⟨nz,s⟩ := T n hn.1
  have v : (a.dial n i : F.K) = A * (j.val n / h.val n) ^ l.relay.q := by
    rw [jg, mul_div_assoc, mul_pow, e, ← mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.mp ha)]
    exact s
  have b : ‖(a.dial n i : F.K)‖ ≤ ‖A‖ := bound n hn.1 i
  rw [v,norm_mul,norm_pow] at b
  have le := le_of_pow_le_pow_left₀ (bulb_pos l.relay).ne' zero_le_one
    ((mul_le_mul_iff_right₀ ha).mp (by simpa only [one_pow,mul_one] using b))
  exact ⟨nz,⟨_,le⟩,rfl,Subtype.ext v⟩

lemma detect {ratio D : ℝ} (r : 1 < ratio) (g : ratio * b < D)
    (vb : vg F.K b) (vd : vg F.K D) (w : Vec d ℝ) :
    ∃ T : Stock.Detect F.K d, T.Works c.deck w ∧ ratio * T.c < T.d ∧
      T.d - T.c = T.scale * (D-b) ∧ T.n = l.relay.q * T.scale ∧
      ∀ x y, c.deck.At w x → c.deck.At w y →
        (T.Close x y ↔ W.near D (a.seat x) (a.seat y)) := by
  have pos : 0 < b := by linarith only [a.pos,a.deep]
  obtain ⟨u,u0,u1,v⟩ := a.shines.dial_small a.still
  obtain ⟨j,⟨z,e⟩,p,h⟩ := VG.between F.K (lt_min pos (neg_pos.mpr (Real.log_neg u0 u1)))
  obtain ⟨s,t⟩ := lt_min_iff.mp h
  have zi : ‖z‖ < 1 := e.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p))
  have zu : u < ‖z‖ := by rw [e, ← Real.log_lt_iff_lt_exp u0]; exact lt_neg.mpr t

  have k := a.tracks w ⟨z,zi.le⟩ (u0.trans zu) zi (fun n hn i =>
    (v _ n hn i).trans ((mul_le_of_le_one_left u0.le
      (Lantern.finger a.τ i : unitBall F.K).property).trans zu.le))
  have : Finite (World.Index S σ) := Finite.of_equiv _ l.e
  have bd := (lt_mul_of_one_lt_left pos r).trans g
  refine TracksDisk.detect ?_ (bulb_pos _) ?_ k a.polar.test
    ((a.valid.equiv D).comap a.p.site) p e s bd vb vd ?_
  · rw [Nat.card_congr l.e.symm,Nat.card_fin]
  · exact iterateFrobenius_inj (unitBall F.K) R.p l.relay.e
  · nlinarith only [g, lt_mul_of_one_lt_left p r]

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
