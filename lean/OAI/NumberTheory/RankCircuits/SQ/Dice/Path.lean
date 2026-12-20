/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
variable [Soundness]

section
variable {g f : a.Profile} {c e : z.G.R} {P Q : k.space.Sub}

theorem peak_safe (m : k.T.Mod c) (b : -1 ≤ a.peak g c P) : k.Safe P := by
  have h : k.T.Mod (a.peak g c P - k.sky.d P).val := by
    unfold peak; vfocus_sum
    intro d; rw [Scale.R.val_sub]
    exact a.b.flash_sky m _ _
  xrtrop only [h,b,k.sky_upper P]

theorem peak_win (m : k.T.Mod c)
    (opt : ∀ U, a.peak g c U ≤ₐ[k.J.v] a.peak g c P) :
    a.Win g c P := by
  refine ⟨spark_fixed fun r => ?_,fun U _ =>
    by xrtrop only [opt U,a.peak_value g c U,a.peak_value g c P]⟩
  have p := a.peak_safe m (g := g) (P := P) (by xrtrop only [opt ⊥,a.peak_bot g c])
  have h : (2 * a.peak g c P + k.spark (r.act P) P).val ≤ₐ[k.J.v]
      (a.peak g c (r.act P ⊓ P) + a.peak g c (r.act P ⊔ P)).val := by
    unfold peak; vfocus_sum
    exact fun d => Bank.flash_drift (a.support g d) (a.quiet g d) c p r
  xrtrop -triggers only [opt (r.act P ⊓ P),opt (r.act P ⊔ P),h]

/-- Adding a maximizer for the stricter profile cannot reduce clipped value. -/
theorem insert (m : k.T.Mod c) (n : k.T.Mod e)
    (le : f ≤ g) (ce : c ≤ e)
    (opt : ∀ U, a.peak f c U ≤ a.peak f c P) (Q) :
    (max (-1) (a.peak g e Q)).val ≤ₐ[k.J.v] (max (-1) (a.peak g e (P ⊔ Q))).val := by
  rcases le_total (a.peak g e Q) (-1) with h|h
  · xrtrop only [h]
  have q := a.peak_safe n h
  have p := a.peak_safe m (g := f) (P := P) (by cash only [opt ⊥,a.peak_bot f c])
  have t : (a.peak f c P + a.peak g e Q + k.spark P Q).val ≤ₐ[k.J.v]
      (a.peak f c (P ⊓ Q) + a.peak g e (P ⊔ Q)).val := by
    unfold peak; vfocus_sum
    exact fun d => Bank.flash_sort (a.support f d)
      (a.b.mask_mono (a.state_mono le d)) ce p q
  xrtrop -triggers only [t,opt (P ⊓ Q),k.spark_nonneg P Q,h]

end

open IPred

/-- Nested optimizer path for decreasing profiles and tilts,
along any small internal transitive relation. -/
theorem path {D B : NSA.Obj.{0}} [k.J.Small D] [Testable B]
    (r : D → D → Prop) (g : B → D → a.Profile) (c : D → z.G.R)
    (tr : ∀ i j t, r i j → r j t → r i t)
    (decr : ∀ b i j, r i j → g b j ≤ g b i ∧ c j ≤ c i)
    (small : ∀ i, k.T.Mod (c i))
    (lr : Legal r := by legal) (lg : Legal g := by legal) (lc : Legal c := by legal) :
    ∃ Z : B → D → k.space.Sub, Legal Z ∧ ∀ b,
      (∀ i j, r i j → Z b j ≤ Z b i) ∧
      ∀ i, a.Win (g b i) (c i) (Z b i) := by
  have le : k.J ≤ z.G := by xtrop
  let : z.G.Small D := Scale.Small.mono inferInstance le
  obtain ⟨P,l,p⟩ := (stocked_sub (fun _ : (B ×ᵢ D) => k.space)).max
    (fun x => a.peak (g (ifst x) (isnd x)) (c (isnd x))) (by unfold peak avg Trial.avg; rich)
  let Y b i (S : IPred D) := P (ipair b i) ⊔ ⋁ₕ j,
    if j ∈ S then (if r i j then P (ipair b j) else ⊥) else ⊥
  refine ⟨fun b i => Y b i fullP,by legal,fun b => ?_⟩
  have opt i U : a.peak (g b i) (c i) U ≤ a.peak (g b i) (c i) (P (ipair b i)) := by
    simpa using p (ipair b i) U
  let part i j := if r i j then P (ipair b j) else ⊥
  have bound (i S U) :
      Y b i S ≤ U ↔ P (ipair b i) ≤ U ∧ ∀ j ∈ S, part i j ≤ U := by
    unfold Y part; rw [sup_le_iff,Sub.join_le_iff]
    exact and_congr_right fun _ => forall_congr' fun j => by by_cases h : j ∈ S <;> simp [h]
  refine ⟨fun i j h => ?_, fun i => a.peak_win (small i) ?_⟩
  · have read t (e : r i t) : P (ipair b t) ≤ Y b i fullP := by
      simpa only [part,ite_eq_left e] using (((bound i fullP _).mp le_rfl).2 t (mem_fullP _))
    refine (bound _ _ _).mpr ⟨read j h, fun t _ => ?_⟩
    unfold part; split
    · exact read t (tr i j t h ‹_›)
    · exact bot_le
  intro U
  have step S j : Y b i (plus j S) = part i j ⊔ Y b i S := by
    apply eq_of_forall_ge_iff
    intro V
    simp only [sup_le_iff,bound,mem_plus,or_imp,forall_and,forall_eq]
    exact and_left_comm
  have start : Y b i emptyP = P (ipair b i) := by
    apply eq_of_forall_ge_iff
    simp [bound]
  have cost := ipred_telescope_thru le
    (fun S => -max (-1) (a.peak (g b i) (c i) (Y b i S))) (by
      intro S j _
      rw [step]
      by_cases h : r i j
      · rw [show part i j = P (ipair b j) from ite_eq_left h]
        obtain ⟨p,q⟩ := decr b i j h
        xrtrop -triggers only [a.insert (small j) (small i) p q (opt j) (Y b i S)]
      · rw [show part i j = ⊥ from ite_eq_right h,bot_sup_eq]
        exact AlmostLE.refl _)
  rw [start] at cost
  xrtrop only [cost,opt i U,opt i ⊥,a.peak_bot (g b i) (c i)]

/-! ## Endpoint criteria -/

variable (g : a.Profile)

/-- Shares of offsets triggering a known endpoint. -/
structure Share where
  test (i) : a.O i → Prop
  legal (i) : Legal (test i)

variable {a} in
def Share.part (w : a.Share) (i) := a.mean i fun o => if w.test i o then 1 else 0

attribute [legal] Share.legal

variable {c : z.G.R}

def covered (w : a.Share) := ∑ i, a.price i * w.part i

/-- Bottom criterion if enough shares presenting the bottom gate. -/
theorem win_bot (w : a.Share) (bottom : ∀ i o, w.test i o → g.gate i o = ⊥)
    (enough : c ≤ a.covered w) :
    a.Win g c ⊥ := by
  refine ⟨(k.clean_bot (le_refl 0) (by trop)).fixed,fun P p => ?_⟩
  have floor : (a.covered w * P.dim).val ≤ₐ[k.T.v] (∑ i, a.p i * a.tax g P i).val := by
    unfold covered; vfocus_sum; intro i
    unfold price Share.part tax; vfocus_sum; intro o
    split
    · rw [bottom i o ‹_›, fee,show (⊥ : a.b.Gate i).2 = ⊥ from rfl, Sub.leak_bot]
      xrtrop only [k.scan_dim (a.b.good i) p,a.b.ν_bounds i,k.dim_space,a.prob i]
    · unfold fee; xrtrop only [a.prob i]
  rw [formula,value_bot]
  xrtrop only [enough,k.sky_upper P,floor]

/-- Top criterion if enough shares presenting the top gate. -/
theorem win_top (w : a.Share) (top : ∀ i o, w.test i o → g.gate i o = ⊤)
    (enough : a.total - a.covered w ≤ c) :
    a.Win g c ⊤ := by
  have u := (k.clean_top (le_refl 0) (by trop)).fixed
  refine ⟨u,fun P p => ?_⟩
  have gap : ((∑ i, a.p i * a.tax g ⊤ i) - (∑ i, a.p i * a.tax g P i)).val ≤ₐ[k.T.v]
      ((a.total - a.covered w) * (k.space.dim-P.dim)).val := by
    unfold total covered; vfocus_sum; intro i
    unfold price Share.part tax; vfocus_sum; intro o
    split
    · rw [top i o ‹_›, fee_top, fee_top]
      xrtrop only
    · have le := a.fee_le u p i (g.gate i o)
      rw [Sub.top_leak] at le
      xrtrop -triggers only [le,a.prob i]
  rw [formula,formula,Sub.dim_top,Bundle.d_top]
  xrtrop only [enough,gap,k.sky_upper P,k.sky_vol]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
