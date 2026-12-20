/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Wafer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open Ballet Sticky



def tag (C : ℝ) := 39 * C + 64

lemma tag_one {C} (h : 1 ≤ C) : 1 ≤ tag C := by unfold tag; linarith

variable {ε : ℝˢ} {r : ℝˢ}

lemma basic (q : Strip) (d : Recipe) (e : Oval ε) :
    (q.slot ε).self / (q.slot ε).mu ≤ ε * std (q.premium d) := by
  rw [q.slot_self e.1,q.slot_mu e.1]
  have h := e.1
  standardize with h
  calc
    _ = ε * (q.blemish / q.vol) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (q.blemish_le d) h.le

def Cheap (q : Strip) (d : Recipe) (ε r : ℝˢ) :=
  r / (q.slot ε).a ≤ 2 * (ε * std (q.premium d))

lemma Cheap.zero (q : Strip) (d : Recipe) (e : Oval ε) : Cheap q d ε 0 := by
  unfold Cheap; rw [zero_div]
  xtrop only [e,show 0 < std (q.premium d) by standardize; exact q.premium_pos d]

lemma Cheap.of_rate (q : Strip) (d : Recipe) (e : Oval ε)
    (h : r ≤ 2 * (std (d.N:ℝ) * (q.slot ε).t) * std (q.taxLog d)) :
    Cheap q d ε r := by
  unfold Cheap
  apply (div_le_div_of_nonneg_right h (q.slot ε).a_pos.le).trans
  rw [q.slot_t e.1,q.slot_a]
  standardize
  unfold Strip.premium
  exact le_of_eq (by ring)

variable [PlaceAPI] {z : Archive} {q : Strip} {d : Recipe} {C : ℝ}

def Major (z : Archive) (C : ℝ) := 1 ≤ C ∧ z.fixture.K ≤ std C

lemma major (z : Archive) : ∃ C, Major z C := by
  obtain ⟨a,h⟩ := bdd_by_real z.fixture.K_bounds.2
  exact ⟨max 1 a,le_max_left ..,(abs_le.mp h).2.trans (by
    change std a ≤ _
    standardize; exact le_max_right ..)⟩

lemma Cheap.toll (p : Cheap q d ε r) (e : Oval ε) (u : 0 ≤ r)
    (c : Major z C) :
    z.fixture.toll (q.slot ε) r ≤ ε * std (tag C * q.premium d) := by
  set t := q.slot ε
  calc
    _ = 39 * z.fixture.K * (t.self/t.mu) + 32 * (r * t.nu / t.mu) := by
      unfold SQ.Fixture.toll SQ.Fixture.debit
      rw [z.fixture.tax_eq]; ring
    _ ≤ 39 * std C * (ε * std (q.premium d)) + 32 * (2 * (ε * std (q.premium d))) := by
      have a : r*t.nu / t.mu ≤ 2*(ε * std (q.premium d)) := le_trans (by
        apply (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left t.nu_bounds.2 u) t.mu_pos.le).trans
        change _ ≤ r / t.a
        exact le_of_eq (by field_simp [t.mu_pos.ne'])) p
      gcongr
      all_goals first | exact c.2 | exact basic q d e | exact a | xtrop only [c.2]
    _ = _ := by standardize; unfold tag; ring

variable {F : Cab z} {j : ℕ} {m : ℕˢ} {D : Rotor z.Spect m}

lemma Pie.cheap (h : Pie F d q j ε D) : Cheap q d ε D.bill := by
  apply Cheap.of_rate q d h.oval
  rw [Rotor.bill,h.w]
  have l : (m:ℝˢ) / pencilWidth ≤ 2 * (std (d.N:ℝ) * (q.slot ε).t) := by
    rw [div_le_iff₀ (by xtrop only), mul_assoc]
    exact h.wide
  exact mul_le_mul_of_nonneg_right l (by standardize; exact (q.tax_pos d).le)

open Curve Bundle

lemma Oven.post (e : Oven ε (q.slot ε))
    {X : (z.main.X (q.slot ε)).Flag} (w : X.box 2) (F : Cab z) :
    let a := z.torque.body (q.slot ε) 0
    Ballet.fee (a ×ᵥ a) ε (e.topping F X) =ₐ[2] 2 * Ballet.fee a ε X := by
  intro a
  have h := height_send (by xtrop only [e]) e.live (pinion F) w
  have d : (a ×ᵥ a).height (e.topping F X) =
      2 * (a ×ᵥ a).height (e.wire.send (pinion F) X) := by
    rw [Oven.topping,e.wire.send_scale,Bundle.height,Bundle.height,dg_scale]
    norm_num
    ring
  rw [Ballet.fee,Ballet.fee,d]
  dsimp only [a] at h ⊢
  xrtrop only [h,e]

variable [SQ.Passage] [SQ.PassagePlus]

omit [PlaceAPI] [SQ.Passage] [SQ.PassagePlus] in
private lemma claim {G g : Scale} (l : g ≤ G) {x : G.R} {a : ℝ} {b : ℝˢ}
    (p : 0 < ε) (m : ε ≺ 1) (f : g.Mod ε⁻¹) (h : |x.val| ≤ₐ[g.v] b) (w : b ≤ ε * std a) :
    Capped (x / G.res ε) a := by
  have : |x.val| ≤ₐ[g.v] ε * std a := by xtrop -triggers only [h,w]
  xrtrop only [this,p,m,f,l]

lemma sold {X : (z.main.X (q.slot ε)).Flag} (e : Oval ε)
    (f : z.torque.f.Mod ε⁻¹) (v : z.fixture.Voucher (q.slot ε) X r)
    (p : Cheap q d ε r)
    (c : Major z C) :
    Capped (Ballet.fee (z.torque.body (q.slot ε) 0) ε X) (tag C * q.premium d) := by
  have m : z.torque.f.Mod r := by
    unfold Cheap at p
    xtrop only [p,e.oven q,v.nonneg,f]
  have h := z.torque.ticket (by xtrop only [e.oven q,f]) v m
  exact claim (by xtrop only) e.1 e.2.1 f h (p.toll e v.nonneg c)

lemma sold2 {X : (z.main.X (q.slot ε)).Flag} (e : Oval ε)
    (f : z.torque.f.Mod ε⁻¹) (v : z.fixture.Voucher (q.slot ε) X r)
    (p : Cheap q d ε r) (c : Major z C) :
    Capped (Ballet.fee (z.torque.body (q.slot ε) 0) ε X) (2 * tag C * q.premium d) :=
  (sold e f v p c).mono (by cash [tag_one c.1,q.premium_pos d])

lemma Pie.price [Keeps z] (h : Pie F d q j ε D)
    (f : z.torque.f.Mod ε⁻¹) (c : Major z C) :
    let a := z.torque.body (q.slot ε) 0
    Capped (Ballet.fee (a ×ᵥ a) ε h.voucher) (2 * tag C * q.premium d) := by
  intro a
  have v := h.valid.voucher_gate z.fixture (by xtrop only [h.oven]) h.sized F.torch
  rw [mul_assoc]
  exact ((sold h.oval f v h.cheap c).mul (HasSt.ofNat _) (by norm_num)).down
    (h.oven.post v.box F).le
