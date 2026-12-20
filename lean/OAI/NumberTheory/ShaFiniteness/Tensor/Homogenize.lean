module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Compatible
public import OAI.NumberTheory.ShaFiniteness.Tensor.GridBlend

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Pre

open Grids

variable {s : Site w B} (P : Pre s)

def family (P : Pre s) (x : V → s.X) : Family s.X where
  f := s.leaf x
  bdd := by
    refine ⟨∑ v, w v * dist (x v) 0, fun q => ?_⟩
    have h := (P.compatible_leaf q).lip x 0
    rw [(P.compatible_leaf q).zero] at h
    exact h

variable (u : Ultrafilter ℕ)

/-- Homogenized price. -/
def mean (x : V → s.X) : s.X := (P.family x).center u

lemma compatible : P.Compatible (P.mean u) := by
  obtain ⟨F,_,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  exact compatible_limit P.compatible_blend (fun x => h (P.family x))

variable {u}

private lemma scaled (hu : (u : Filter ℕ) ≤ atTop) (p : ℚ) (x : V → s.X) :
    P.mean u (fun v => dil (scale p) (x v)) = dil (scale p) (P.mean u x) := by
  let a := P.family x
  let b : Family s.X := ⟨fun q => a.f (q + p), by
    obtain ⟨R,hR⟩ := a.bdd; exact ⟨R, fun _ => hR _⟩⟩
  let c := P.family (fun v => dil (scale p) (x v))
  change c.center u = dil (scale p) (a.center u)
  rw [Family.reindex (b := b) (a := a) hu p (fun _ => rfl)]
  obtain ⟨F,hF,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  refine tendsto_nhds_unique_of_eventuallyEq (h c)
    (tendsto_const_nhds.dil (h b)) (.of_forall fun t => ?_)
  induction t with
  | fork _ _ _ hl hr => simp only [Blend.eval, hl, hr, dil_chord]
  | leaf q =>
      change s.leaf _ q = dil (scale p) (s.leaf x (q + p))
      have hp := scale_pos p
      have hq := scale_pos q
      simp only [Site.leaf, dil_dil hq.le hp.le,
        dil_dil hp.le (inv_nonneg.mpr (scale_pos _).le)]
      rw [scale_add, show scale p * (scale q * scale p)⁻¹ = (scale q)⁻¹ by field_simp]

lemma dilate (hu : (u : Filter ℕ) ≤ atTop) (x : V → s.X) (r : ℝ) :
    P.mean u (fun v => dil r (x v)) = dil r (P.mean u x) := by
  rcases le_or_gt r 0 with hr|hr
  · simp only [dil_nonpos hr]
    exact (P.compatible u).zero
  rw [← Real.exp_log hr]
  generalize Real.log r = z
  refine Rat.denseRange_cast.induction_on z ?_ (fun q => P.scaled hu q x)
  have := (P.compatible u).cont
  exact isClosed_eq (this.comp (by fun_prop)) (by fun_prop)

def model (hu : (u : Filter ℕ) ≤ atTop) : TensorModel s where
  block := P.block
  phi := P.mean u
  law := (P.compatible u).toPriceLaw
  dilate := P.dilate hu
  ch_on := P.ch_on
  price_on := P.price_on
  phi_on := (P.compatible u).on_block
  price_add := P.price_add
  phi_add := (P.compatible u).add
  tensor := P.tensor

lemma approx (hu : (u : Filter ℕ) ≤ atTop)
    (bill : ℚ → (B → ℝ) → ℝ) (fee : ∀ q, IsFee (bill q))
    (low : ∀ᶠ n in (u : Filter ℕ), avg n (bill · s.budget) ≤ 2) :
    (P.model hu).Approx bill := by
  let g (q : ℚ) := if bill q s.budget ≤ 21 then (1 : ℝ) else 0
  have hg (q) : g q ≤ 1 := by unfold g; split <;> norm_num
  have high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g := by
    filter_upwards [low] with n hn
    have pt : (fun _ => (21 : ℝ)) ≤ (21 : ℝ) • g + (bill · s.budget) := by
      intro q
      change 21 ≤ 21 * g q + bill q s.budget
      unfold g
      split <;> linarith [(fee q).nonneg s.budget_nonneg]
    have h := Grids.mono n pt
    rw [Grids.const, map_add, map_smul, smul_eq_mul] at h
    linarith
  obtain ⟨F,hF,hg',lim⟩ := blend_filter s.X hg high
  intro x ε hε
  obtain ⟨t,ht,ht'⟩ := ((Metric.tendsto_nhds.mp (lim (P.family x)) ε hε).and hg').exists
  exact ⟨t,ht.le,ht'⟩

end Pre

theorem Selection.tensorize {M : Type*} {s : M → Site w B} (select : Selection s)
    (bill : ℚ → (B → ℝ) → ℝ)
    (fee : ∀ q, IsFee (bill q))
    (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill := by
  obtain ⟨i,hi⟩ := init
  let g (n : ℕ) (b : B → ℝ) := Grids.avg n (bill · b)
  obtain ⟨m,⟨P⟩,hm⟩ := select g (Grids.fee fee) ⟨i, Grids.upper hi⟩
  let f := atTop ⊓ 𝓟 {n | g n (s m).budget ≤ 2}
  have : f.NeBot := frequently_iff_neBot.mp hm
  have h := Ultrafilter.of_le f
  exact ⟨m, _, P.approx (h.trans inf_le_left) bill fee
    (le_principal_iff.mp (h.trans inf_le_right))⟩

end Tensor
end OAI.NumberTheory.ShaFiniteness
