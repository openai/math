module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Repatriate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Cash-coordinate metric and twin-digit centers
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

variable (m : Booth S F A)

open Real _root_.WittVector IsUltrametricDist

lemma offer_norm (w : F.W) : ‖m.offer w‖ ≤ 1 :=
  (m.t.theta_range _).mp ⟨w,rfl⟩

lemma cash_lift {z : m.cash} (hz : ‖z‖ ≤ 1) :
    ∃ w, m.offer w = z ∧ ‖WB.of w‖ = ‖z‖ := by
  obtain ⟨x,h⟩ := Untilt.exists_eval_teichmuller m.t.primitive ⟨z,hz⟩
  refine ⟨teichmuller R.p x, (m.t.theta_of _).trans (Subtype.ext_iff.mp h), ?_⟩
  rw [WB.of_teichmuller, WB.norm_teich]
  exact (Untilt.norm_eval_teichmuller m.t.primitive x).symm.trans (congrArg norm h)

/-- On integral points cash precision suffices for the whole string, not just a lat part. -/
lemma close {x y : m.Scripts} {d : ℝ} (hd : 0 < d)
    (hy : ∀ i, ‖y i‖ ≤ 1) (he : ∀ i, ‖x i - y i‖ ≤ exp (-d)) :
    m.C.Near (.const d) (m.portrait x) (m.portrait y) := by
  choose v hv _ using fun i => m.cash_lift (hy i)
  choose w hw h using fun i => m.cash_lift ((he i).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)))
  have e : m.offer ∘ (w+v) = x := funext fun i => by
    rw [Function.comp_apply,Pi.add_apply,map_add,hw,hv,sub_add_cancel]
  rw [← e, ← (show m.offer ∘ v = y from funext hv), portrait_offer, portrait_offer]
  apply m.c.face_near m.C m.t m.tag m.s m.f m.g hd

  intro i
  apply congrArg (F.sieve _ _)
  apply Ideal.Quotient.eq.mpr
  rw [Pi.add_apply, add_sub_cancel_right, Tags.comap_depth, Tags.mem_integralDepth_iff_mer, h i]
  exact he i

def jingle (z : F.K) : m.cash :=
  m.t.theta (WB.teich R.p z)

lemma jingle_norm (z) : ‖m.jingle z‖ = ‖z‖ :=
  m.t.norm_theta_teich z

@[simp] lemma jingle_zero : m.jingle 0 = 0 :=
  norm_eq_zero.mp (by rw [m.jingle_norm,norm_zero])

@[simp] lemma jingle_one : m.jingle 1 = 1 := by simp [jingle]

lemma jingle_offer (x : unitBall F.K) :
    m.jingle x = m.offer (teichmuller R.p x) := by
  rw [offer, RingHom.comp_apply, WB.of_teichmuller]
  rfl

abbrev pcoin : m.cash := R.p

lemma norm_pcoin : ‖m.pcoin‖ = exp (-m.P) := by
  have h : m.offer ((R.p : F.W) - teichmuller R.p m.q) = 0 := m.t.theta_alpha
  rw [map_sub, map_natCast, sub_eq_zero, ← jingle_offer] at h
  rw [pcoin, h, jingle_norm]
  exact m.norm_q

private lemma small (w : F.W) (hw : ‖constantCoeff w‖ ≤ exp (-m.P)) :
    ‖m.offer w‖ ≤ exp (-m.P) := by
  obtain ⟨r,h⟩ := Witt.p_dvd_sub w
  have e := congrArg m.offer h
  rw [map_sub, map_mul, map_natCast, ← jingle_offer] at e
  rw [sub_eq_iff_eq_add.mp e]
  apply (norm_add_le_max ..).trans
  rw [norm_mul, jingle_norm]

  exact max_le ((mul_le_of_le_one_right (norm_nonneg m.pcoin) (m.offer_norm _)).trans m.norm_pcoin.le) hw

-- Separation in characteristic > 2.
lemma uadd {L : Type} [NormedField L] [IsUltrametricDist L] {x y : L} {b : ℝ}
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖x+y‖ ≤ b :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma usub {L : Type} [NormedField L] [IsUltrametricDist L] {x y : L} {b : ℝ}
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖x-y‖ ≤ b := by
  rw [sub_eq_add_neg]
  exact uadd hx (by rwa [norm_neg])

private lemma two_unit (hp : 2 < R.p) : ‖(2:F.K)‖ = 1 := by
  obtain ⟨k,h⟩ := (Fact.out : R.p.Prime).odd_of_ne_two hp.ne'
  have e := CharP.cast_eq_zero F.K R.p
  rw [h] at e
  push_cast at e
  apply le_antisymm
  · simpa using norm_intCast_le_one F.K 2
  · have hk : ‖(k:F.K)‖ ≤ 1 := by simpa using norm_intCast_le_one F.K k
    calc
      1 = ‖(2:F.K)*k‖ := by rw [eq_neg_of_add_eq_zero_left e, norm_neg,norm_one]
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hk

def Chime (x : m.cash) (a : F.K) :=
  ∀ z, ‖z-a‖ ≤ exp (-m.P) → ∃ n : ℤ, ‖x + m.jingle z - n‖ ≤ exp (-m.P)

private lemma either {a b : F.K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a-b‖ = 1) :
    ‖a‖ = 1 ∨ ‖b‖ = 1 := by
  rw [sub_eq_add_neg] at h
  have g := norm_add_le_max a (-b)
  rw [h,norm_neg,le_max_iff] at g
  exact g.imp ha.antisymm hb.antisymm

lemma twins {x : m.cash} (hx : ‖x‖ ≤ 1) :
    ∃ a b, m.Chime x a ∧ m.Chime x b ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖a-b‖ = 1 := by
  obtain ⟨w,rfl,_⟩ := m.cash_lift hx
  let j (n : ℤ) := (n : F.K) - constantCoeff w
  have le n : ‖j n‖ ≤ 1 := usub (norm_intCast_le_one ..) (constantCoeff w).2
  have ch (n : ℤ) : m.Chime (m.offer w) (j n) := by
    intro z hz
    have zz : ‖z‖ ≤ 1 :=
      sub_add_cancel z (j n) ▸ uadd
        (hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr m.P_pos.le))) (le n)
    use n
    rw [m.jingle_offer ⟨z,zz⟩, ← map_add, ← map_intCast m.offer, ← map_sub]
    apply m.small
    rw [map_sub, map_intCast, map_add, show constantCoeff (teichmuller R.p _) = _ from
      teichmuller_coeff_zero R.p (⟨z,zz⟩ : unitBall F.K)]
    simpa [j, show ∀ a b c : F.K, b + a - c = a - (c - b) from fun _ _ _ => by abel] using hz
  have d : ‖j 0 - j 1‖ = 1 := by unfold j; rw [sub_sub_sub_cancel_right]; simp
  have d' : ‖j 0 - j (-1)‖ = 1 := by unfold j; rw [sub_sub_sub_cancel_right]; simp
  have u : ‖j 1 - j (-1)‖ = 1 := by
    unfold j; rw [sub_sub_sub_cancel_right]; push_cast; rw [sub_neg_eq_add,one_add_one_eq_two]
    exact two_unit m.hp
  by_cases h : ‖j 0‖ = 1
  · rcases either (le _) (le _) u with k|k
    · exact ⟨_,_,ch _,ch _,h,k,d⟩
    · exact ⟨_,_,ch _,ch _,h,k,d'⟩
  · exact ⟨_,_,ch _,ch _,(either (le _) (le _) d).resolve_left h,
      (either (le _) (le _) d').resolve_left h,u⟩

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
