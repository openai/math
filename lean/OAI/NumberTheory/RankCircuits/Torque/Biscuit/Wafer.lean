/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Pie

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open Ballet Sticky


variable [PlaceAPI] {z : Archive} {F : Cab z} {ε : ℝˢ}
  {d : Recipe} {q : Strip} {j : ℕ} {m : ℕˢ} {D : Rotor z.Spect m}
  {s : Dir} {o : Orders z.Spect}

lemma mark_ramp (F : Cab z) (d q j) (e : Oval ε) :
    F.mark d q j ε (q.slot ε) • z.main.rampX (q.slot ε) = z.main.rampX (q.slot ε) :=
  (e.oven q).mast_ramp ..

lemma mark_ribbon (F : Cab z) (d q j) (e : Oval ε) (a b) :
    F.mark d q j ε (q.slot ε) • ribbon d q F (q.slot ε) a b = ribbon d q F (q.slot ε) a b :=
  (e.oven q).mast_stripe F (F.word_load _ _ _ _ e.eps)
    (ribbon_striped d q F (e.oven q) a b)

lemma moved_run (F : Cab z) {t : Slot} (e : Oval ε) (p : HParam) (d q j) (f : Paint lane) :
    F.mark d q j ε t • (F.stage ε p t).actor.run f =
      (tack F t p (F.word d q j ε) (wrap F f)).scale ε⁻¹ := by
  change _ • F.turn _ _ • F.base _ _ _ = _
  rw [F.base_eq e.eps,act_scale,act_scale]; rfl

namespace Pie
variable (h : Pie F d q j ε D)
include h

variable (G : Gear z.rankR)
local notation "τ" => q.slot ε
local notation "L" => F.dance G d q ε
local notation "M" => F.mark d q

def voucher := h.oven.topping F (D.gate F.torch τ)

lemma salt_eq (r : Star F d q ε D s o) :
    (L).sorted j s = h.oven.topping F (D.sorted z τ o) := by
  let b := fun i => -s.b (stageBin i)
  let u := fun i => -s.m (stageBin i)
  let Z := fun i => ribbon d q F τ (b i) (u i)
  let c := std (2 / (d.N:ℝ))
  have m₀ : z.main.G.Mod c := by unfold c; xtrop only
  have e : 2 * D.a = c := by
    unfold c
    rw [h.a]
    standardize; simp [div_eq_mul_inv]
  have st (i) : (z.helm τ).Striped ((pinion F).take i ((2:ℝˢ) • D.paint o)) (Z i) := by
    rw [← r.2.1,icing_take]
    exact ribbon_striped _ _ F h.oven _ _
  have s₀ (i : Bool) :
      ((L).M (reg j (stageBin i))).move ((L).step (b i) (u i) (2/d.N)) =
        Z i + (z.main.rampX τ).scale c m₀ := by
    change M _ ε τ • (ribbon d q F τ (b i) (u i) + (z.main.rampX τ).scale c m₀) = _
    rw [act_add,act_scale,mark_ribbon _ _ _ _ h.oval,mark_ramp _ _ _ _ h.oval]
  have app := h.oven.bite_sorted F h.valid o Z st e (mc:=m₀)
  dsimp only at app
  rw [app, ← s₀, ← s₀]
  rfl

lemma wafer (p : HParam) (n : NS p) (R : Card) (g : Glaze z D o (infusion F d q ε R))
    (k a : ℝ) (l : 0 ≤ a) :
    Blur ((L).setting j k (F.stage ε p τ).actor R a)
      (h.oven.cookie F (wheat F τ p D.k (steam F d q j ε k)
        (infusion F d q ε R) (ε * std (q.δ d * a)))) := by
  let b := fun i => q.δ d * R.b (stageBin i)
  let u := fun i => q.δ d * R.m (stageBin i)
  let Z := fun i => ribbon d q F τ (b i) (u i)
  let c := std (q.δ d * a)
  have m₀ : z.main.G.Mod c := by unfold c; xtrop only
  have e : ε⁻¹ * min 1 (max (ε*c) 0) = c := by
    have p₀ : 0 ≤ c := by unfold c; standardize; exact mul_nonneg (q.δ_pos d).le l
    rw [max_eq_left (mul_nonneg h.oval.1.le p₀),min_eq_right (by unfold c; xtrop only [h.oval])]
    exact inv_mul_cancel_left₀ h.oval.1.ne' _
  have st (i) : (z.helm τ).Striped ((pinion F).take i (ε⁻¹ • infusion F d q ε R)) (Z i) := by
    rw [infusion,icing_vote _ _ _ _ _ _ h.oval]
    exact ribbon_striped _ _ F h.oven _ _
  have mi : z.main.G.Mod ε⁻¹ := by xtrop only [h.oval]
  have w (i : Bool) :
      ((L).M (reg j (stageBin i))).move ((L).pose j k (F.stage ε p τ).actor R a (stageBin i)) =
        (tack F τ p ((pinion F).take i D.k) ((pinion F).take i (steam F d q j ε k))).scale ε⁻¹ mi +
          Z i + (z.main.rampX τ).scale c m₀ := by
    change M _ ε τ • ((F.stage _ _ _).actor.run _ + ribbon d q F τ (b i) (u i) +
      (z.main.rampX τ).scale c m₀) = _
    rw [act_add,act_add,act_scale,mark_ribbon _ _ _ _ h.oval,mark_ramp _ _ _ _ h.oval,
      moved_run _ h.oval,h.stroke,braid_take,steam,braid_take]
    rfl
  have app := h.oven.bite n h.rig (h.breeze k) g.1 Z st e (mb:=m₀)
  dsimp only at app
  rw [← w, ← w] at app
  exact app

lemma gate (dy : Discrepancy F y₀ y₀ ε⁻¹)
    (dx : Discrepancy F G.ex y₀ ε⁻¹) :
    (L).Gate j h.voucher where
  box := h.oven.topping_box F (h.oven.gate_box h.valid)
  size s := by
    obtain ⟨o,r⟩ := h.star s
    rw [voucher,h.salt_eq G r,h.oven.weight F h.valid r.1]
    xtrop -triggers only
  match_pair k s S T a b := by
    obtain ⟨o,r⟩ := h.star s
    let X := tack F τ y₀ D.k (steam F d q j ε k)
    let u := 2 * z.main.G.res ε⁻¹ * (X.npair (D.gate F.torch τ) - X.npair (D.sorted z τ o))
    have e {Y} (t : (L).Setting j k s Y) :
        h.voucher.npair Y - ((L).sorted j s).npair Y =ₐ[2] u := by
      rw [voucher,h.salt_eq G r]
      rcases t with ⟨p,A,a,sel,b,c,rfl⟩
      have g := r.2.2 A b
      rcases sel with rfl | rfl
      · exact h.oven.smear_diff dy (h.butter k) h.bill r.1 g
          (h.wafer G y₀ (ns_std _) A g k a c)
      · exact h.oven.smear_diff dx (h.butter k) h.bill r.1 g
          (h.wafer G G.ex (ns_std _) A g k a c)
    xtrop -triggers only [e a,e b]
