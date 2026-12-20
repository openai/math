module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Sees
public import OAI.NumberTheory.RankCircuits.DeskTheory.Vanish
public import OAI.NumberTheory.RankCircuits.DeskTheory.Behind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open scoped RealInnerProductSpace Pointwise

/-- A wall held at arbitrarily far depth (uniform in a cell). -/
def Far (x : Clock → Session S v Ω) (h : ℝ) (f : Ω → α) (F : Frame S) (U : Set F.M) :=
  ∀ B : ℝ, ∀ᶠ s in horizon, ∃ z : F.M,
    (x s).c.Holds (Scene.shift h (F.site z)) f ∧ ∀ q ∈ U, B ≤ ⟪z,q⟫

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → Session S v Ω} {R : Arena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

variable {f : α → β} {F : Frame S} {U : Set F.M}

lemma Sees.wall (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Cp v.1) (hg : ∀ b, ‖g b‖ ≤ 1) :
    w.N ((Word.leaf (g ∘ f)).cut F U i) = 0 := by
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto' Real.tendsto_exp_neg_atTop_nhds_zero
  intro B
  apply le_of_tendsto (hx.atWord _)
  filter_upwards [hx.exposed,d B] with s o t
  obtain ⟨z,hz,e⟩ := t
  exact R.wall o.valid h F z _ (o.held.comp (g ∘ f)) (hz.comp g) (fun _ => hg _) i B e

lemma Sees.proj_zero (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Ainf v.1) :
    w.proj F U (g ∘ f) = 0 := by
  rw [World.proj_eq_zero_iff _ F i]
  intro j
  let t := (v.1.val : ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  have dz : Far x h (f ∘ a) F (t • U) := by
    intro B
    filter_upwards [d (B/t)] with _ k
    obtain ⟨z,m,e⟩ := k
    refine ⟨z,m,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [real_inner_smul_right]
    exact (div_le_iff₀' ht).mp (e q hq)
  exact hx.wall (i.smul ht) dz (fun b => W.ghost j (g b)) (fun _ => W.norm_ghost_le ..)

omit [Finite Ω] [Nonempty Ω] [NumberField K] in
lemma far_ray {g : Ω → α} (n : F.M)
    (hn : ∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫)
    (ray : ∀ e : ℝ, 0 ≤ e → ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (Scene.shift h (t • F.site n)) g) :
    Far x h g F U := by
  intro B
  obtain ⟨b,bp,bq⟩ := hn
  filter_upwards [ray (max 0 (B/b)) (le_max_left ..)] with s r
  obtain ⟨t,ht,m⟩ := r
  obtain ⟨tp,tq⟩ := max_le_iff.mp ht
  refine ⟨t • n,?_,?_⟩
  · rw [Frame.site, Scene.Apt.site_smul _ tp]
    exact m
  · intro q hq
    rw [real_inner_smul_left]
    exact ((div_le_iff₀ bp).mp tq).trans (mul_le_mul_of_nonneg_left (bq q hq) tp)

lemma Sees.vanish (hx : Sees R x h a w)
    (d : ∀ e : ℝ, ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (S.core t) (f ∘ a)) :
    w.Vanish f := by
  rintro F U i ⟨u,_,up,uq⟩
  apply hx.proj_zero i
  apply far_ray F.H ⟨u,up,fun q hq => by rw [F.inner_H]; exact (uq hq).1.le⟩
  intro e ep
  filter_upwards [d (e+h)] with _ r
  obtain ⟨t,ht,m⟩ := r
  have le := le_sub_iff_add_le.mpr ht
  refine ⟨t-h,le,?_⟩
  rw [Frame.site_H, Scene.smul_core (ep.trans le), Scene.shift_core, mul_one,
    sub_add_cancel]
  exact m

lemma Sees.forward [Finite α] {z : Reel C Ω α}
    (hx : Sees R x h z.port w) (hz : z.Behind)
    (add : ∀ᶠ s in horizon, ∃ d, (x s).c = (z.shot s).cfg + d) :
    w.Forward := by
  apply w.forward_of_sep
  intro F i j ne
  obtain ⟨f,t,n⟩ := hz ne
  let g : Bool → Cp v.1 := fun b => if b then 1 else 0
  refine ⟨g ∘ f, ?_, ?_⟩
  · rintro U c ⟨u,un,uq⟩
    have dz : Far x h (f ∘ z.port) F U := by
      apply far_ray (-F.H) ⟨-u, neg_pos.mpr un,fun q hq => by
        rw [inner_neg_left,F.inner_H]; exact neg_le_neg (uq q hq).le⟩
      intro e ep
      filter_upwards [add, t (h-e)] with s p t
      obtain ⟨d,r⟩ := p
      obtain ⟨b,le,m⟩ := t
      have l : e ≤ h-b := by linarith
      refine ⟨h-b,l,?_⟩
      rw [Frame.site_neg_H, Scene.smul_core (ep.trans l), Scene.shift_core,
        show (h-b)*-1+h = b by ring, r]
      exact m.add
    exact norm_eq_zero.mp (hx.wall c dz g (by rintro (_|_) <;> simp [g]))
  · simp only [Function.comp_apply]
    revert n
    cases f i <;> cases f j <;> simp [g]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
