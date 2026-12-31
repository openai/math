module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Flutter
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitSplit

/-! # Pulse readout of a paired flutter -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {F : FieldOver R.toGround}
variable {S : Shape R} {C : Scene S F}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "L" => Laurent R.p O
local notation "kL" => Laurent R.p (resField F.K)
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
local notation "ρ" => Frame.red R.p F.K
open Shape Gauge
variable {I : Type}
local notation "Ω" => (I → O)
local notation "res" => unitBall.residue F.K
open MvPolynomial
lemma digit_shift (x y h : kL) (g : h.Fil 0)
    (e : x - y = Laurent.pz _ _ (-1) * h) :
    x.digit (-1) - y.digit (-1) = h.digit 0 := by
  have eq : (x-y).Fil (-1) := by rwa [e,Laurent.fil_pz_mul,sub_self]
  obtain ⟨n,hn⟩ := x.exists_fil
  obtain ⟨z,hz⟩ := Laurent.exists_digit (p := R.p)
    (fun i => if i < -1 then x.digit i else 0) ⟨n,fun i hi => by simp [hn i hi]⟩
  have hz' (i) : z.digit i = if i < -1 then y.digit i else 0 := by
    rw [hz]; split; exact Laurent.fil_sub_iff.mp eq _ ‹_›; rfl
  have f : (x-z).Fil (-1) := Laurent.fil_sub_iff.mpr fun i hi => by rw [hz,ite_eq_left hi]
  have t := f.digit_sub (eq.symm.trans f)
  rwa [Laurent.digit_split hz,Laurent.digit_split hz',ite_eq_right (lt_irrefl _),
    ite_eq_right (lt_irrefl _),sub_sub_sub_cancel_right,e,Laurent.digit_pz_mul,
    sub_self,eq_comm] at t


lemma fil_zero (w : A) : (ρ (ι w)).Fil 0 := by
  change (ρ (Frame.of (Laurent.of w))).Fil 0
  rw [Frame.red_of]
  exact (Laurent.fil_of _).map _

variable {b : Prism F} {c : C.Framed}
variable (X Y : Flutter b c I) (s : ℝ)

def beat (r : S.Rung) := phase (rungEquiv.symm r).2.1

lemma beat_to (i) (r : (S.profile i).SliceIdx) :
    beat (toRung ⟨i,r⟩) = phase r.1 := by
  change beat (rungEquiv (S := S) ⟨i,r⟩) = _
  unfold beat
  rw [Equiv.symm_apply_apply]

structure Signal (r : S.Rung) (f : Ω → O) : Prop where
  poly : ∃ n : ℕ, ∃ p : MvPolynomial I O, ∀ z, p.eval z = f z ^ (R.p ^ n)
  res_shift (z z' : Ω)
    (sync : ∀ j, beat j < beat r → flash X Y z j = flash X Y z' j) :
    res (f z) - res (f z') = (flash X Y z r - flash X Y z' r).digit 0

lemma pulse_aux (le : b.a ≤ s) (i) (r : (S.profile i).SliceIdx) :
    ∃ f, Signal X Y (toRung ⟨i,r⟩) f ∧ ∀ t ≤ s, ∀ z : Ω,
      Spot F (C.tag ⟨i,r.1⟩) t (bite (X.x z) (Y.x z) i r)
        (‖f z‖ ≤ Real.exp (-(t-b.a))) := by
  rcases r with ⟨j,w⟩
  obtain ⟨v,⟨m,h,r,a⟩,k⟩ := glow X Y i le j
  let e := ((S.profile i).step j).factor
  obtain ⟨y,hy⟩ := (shimmer_iff F _).mp (h e w.1 w.2) s
  let l (z : Ω) : L := Laurent.map (eval z) y
  have hl (z) : Laurent.map res (l z) = v z e w.1 w.2 := by
    have d := red_zero (b.pos.trans_le le) _ (hy z)
    rw [map_sub,Frame.red_of,sub_eq_zero] at d
    rw [← r]
    exact d.symm
  refine ⟨fun z => (l z).digit (-1),⟨digit_poly F y,fun z z' hz => ?_⟩,?_⟩
  · rw [← Laurent.digit_map,← Laurent.digit_map,hl,hl]
    apply digit_shift (F := F)
    · exact ((fil_zero _).sub (fil_zero _)).sub ((fil_zero _).sub (fil_zero _))
    · have sync : Sync X Y i (phase j) z z' :=
        fun j' h' _ => hz _ (by rw [beat_to,beat_to]; exact h')
      rw [← Matrix.sub_apply, ← Pi.sub_apply,k z z' sync]
      exact Step.off_apply _ _ w
  intro t ht z
  have mw := (qt_iff ..).mp (a z) e w.1 w.2
  have ne : w.1.val ≠ w.2.val := fun h => w.2.property (h ▸ w.1.property)
  simp only [Pi.add_apply,Pi.one_apply,Matrix.add_apply,Matrix.one_apply_ne ne, zero_add,
    Pi.smul_apply,Matrix.smul_apply,smul_eq_mul] at mw
  let f := Laurent.teich R.p b.α * l z
  have hm : bite (X.x z) (Y.x z) i ⟨j,w⟩ - Frame.of f ∈ J t := by
    apply F.osc.depth_anti ht
    unfold f
    rw [map_mul]
    have h' := add_mem mw (Ideal.mul_mem_left _ b.depth (hy z))
    rwa [mul_sub, sub_add_sub_cancel] at h'
  have E : ‖f.digit (-1)‖ ≤ Real.exp (-t) ↔
      ‖(l z).digit (-1)‖ ≤ Real.exp (-(t-b.a)) := by
    unfold f
    rw [Laurent.digit_teich_mul,norm_mul,b.norm,← mul_le_mul_iff_right₀
      (Real.exp_pos (-b.a)) (b := ‖(l z).digit (-1)‖),
      ← Real.exp_add, show -b.a + -(t-b.a) = -t by ring]
  dsimp only
  rw [← E]
  exact spot_of_approx _ f hm

lemma pulse :
    ∃ f : S.Rung → Ω → O, (∀ r, Signal X Y r (f r)) ∧
      ∀ t ∈ Set.Icc b.a s, ∀ z : Ω,
        C.Near (.const t) (X.x z).strings (Y.x z).strings ↔
          ∀ r, ‖f r z‖ ≤ Real.exp (-(t-b.a)) := by
  choose f hf hs using pulse_aux X Y _ (le_max_left b.a s)
  let g (r : S.Rung) := f (rungEquiv.symm r).1 (rungEquiv.symm r).2
  have eq (i r) : g (toRung ⟨i,r⟩) = f i r := by
    change g (rungEquiv ⟨i,r⟩) = _
    unfold g
    rw [Equiv.symm_apply_apply]
  refine ⟨g,fun r => ?_,fun t ht z => ?_⟩
  · obtain ⟨⟨i,r⟩,rfl⟩ := bijective_toRung.2 r
    rw [eq]
    exact hf i r
  rw [← rungEquiv.forall_congr_right, Sigma.forall]
  apply sweep b.pos ht.1 _ _ ((X.near z).symm.trans (Y.near z))
  intro i r
  change Spot _ _ _ _ (‖g (toRung ⟨i,r⟩) z‖ ≤ _)
  rw [eq]
  exact hs i r t (ht.2.trans (le_max_right ..)) z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
