module

public import OAI.NumberTheory.RankCircuits.Aero.Fence
public import OAI.NumberTheory.RankCircuits.Aero.Rail

/-! # Ticket convexity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


open Geo PF

variable [Finite α] [Nonempty α]
  {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ} (σ : K →+* L)

namespace Truss
variable {T : Truss K α} (m : Mesh)


lemma Script.cover (s : Script T n) (p : T.Pos S) (hp : T.Separates)
    (i : State S v na k) (b : ℝ) :
    cost (s.act (plain i.price) σ p) ≤ b ↔
      i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor) ≤ ↑(s.rent p + b) := by
  have h : σ ∘ s.tensor ≠ 0 := fun e =>
    s.tensor_ne hp (funext (fun x => σ.injective (by simpa using congrFun e x)))
  rw [cost_act s hp,EReal.coe_le_coe_iff, i.price.val_eq_real _ h,WithBot.coe_le_coe,
    sub_le_iff_le_add',plain]


lemma envelope (hn : 0 < n) (p : T.Pos S) (hp : T.Separates)
    (i : State S v na k) (b : ℝ) :
    n * play σ m n (showAt p) i ≤ b ↔
      ∀ o, let s := (Election.mk (T:=T) (n:=n) m o).script i.t
        i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor) ≤ ↑(s.rent p + b) := by



  have hs := (sep_iff p).mpr hp
  constructor
  · intro h o
    exact (Script.cover σ _ _ hp _ _).mp
      ((le_peak hn hs ((Election.mk m o).script _ |>.act_mem ..)).trans (EReal.coe_le_coe h))
  intro h
  obtain ⟨u,hu,e⟩ := peak_witness (plain i.price) σ m i.t hn hs
  rw [acts] at hu
  obtain ⟨o,rfl⟩ := hu
  exact EReal.coe_le_coe_iff.mp (e.ge.trans ((Script.cover σ _ _ hp _ _).mpr (h o)))


namespace Rail
variable (g : T.Rail S)

lemma local_bound (hr : g.r ∈ Set.Ioo 0 1) (hs : T.Separates) (p : Rep S v na k)
    (hn : 0 < n) (f : Grid T.Leg → ℝ)
    (hf : ∀ z, ∀ᶠ i in p.f, n * play σ m n (showAt (g.pos z)) i ≤ f z)
    (b : ℝ) (hb : (1-g.r) * f (fun _ => .L) + g.r * f (fun _ => .R) < b) :
    ∀ᶠ i in p.f, n * play σ m n (showAt (g.pos (fun _ => .M))) i ≤ b := by
  simp only [envelope σ m hn _ hs,eventually_all]

  intro o
  let e : Election T n := ⟨m,o⟩
  obtain ⟨A,hA⟩ := g.site_cap p
  obtain ⟨B,hB⟩ := g.pitch_cap e
  let C := max 0 (max A B)
  have ac : A ≤ C := le_max_of_le_right (le_max_left ..)
  have bc : B ≤ C := le_max_of_le_right (le_max_right ..)
  obtain ⟨η,hη,slope⟩ := landscape (length:=g.length) hr (fun _ => abs_nonneg _)
    hb (show 0 ≤ C from le_max_left ..)
  filter_upwards [eventually_all.mpr hf,hA,g.near e p hη] with i hi hia hin
  rw [← placement]
  refine slope i.price _ 0 (hia.1.trans ac) (fun d u => (hia.2 d u).trans ac)
    _ hin _ (g.drift e i.t) _ _ (fun d =>
      (hB i.t (by exact_mod_cast i.pos) d).trans (add_le_add bc le_rfl)) ?_
  intro z
  rw [placement]
  exact (envelope σ m hn _ hs _ _).mp (hi z) o


private lemma pass {J : Type} (l r x : J)
    {μ : Mean (Rep S v na k)} {f : J → State S v na k → ℝ} {F : J → ℝ} {t : ℝ}
    (hf : ∀ j, Quote μ (f j) (F j))
    (h : ∀ (p : Rep S v na k) (y : J → ℝ), (∀ j, ∀ᶠ i in p.f, f j i ≤ y j) →
      ∀ b, (1-t)*y l + t*y r < b → ∀ᶠ i in p.f, f x i ≤ b) :
    F x ≤ (1-t)*F l + t*F r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (hf x).le' ((((hf l).const_mul _).add ((hf r).const_mul _)).add
    (quote_const μ ε)) fun p => ?_
  let w j := resolve (f j) p
  have hf' j : Tendsto (f j) p.f (𝓝 (w j)) := (hf j).stable p
  let b := (1-t)*w l + t*w r + ε/2
  have hh := h p (fun j => w j + ε/4) (fun j => (hf' j).eventually (ge_mem_nhds (by linarith)))
    b (by unfold b;linarith)
  exact EventuallyLE.trans (g:=fun _ => b) hh (((((hf' l).const_mul (1-t)).add ((hf' r).const_mul t)).add_const ε).eventually
    (le_mem_nhds (show b < _ by unfold b;linarith)))


end Rail
variable [NumberField K] {σ} (μ : Mean (Rep S v na k)) (hσ : Mode σ v na k) (hn : 0 < n)

include hσ hn

lemma Rail.ride_bound (g : T.Rail S) (hr : g.r ∈ Set.Ioo 0 1)
    (hv : ∀ z, (showAt (g.pos z)).Valid) :
    ticket μ σ m n (showAt (g.train.ride ((1-g.r)*g.x + g.r*g.y))) ≤
      (1-g.r) * ticket μ σ m n (showAt (g.train.ride g.x)) +
        g.r * ticket μ σ m n (showAt (g.train.ride g.y)) := by
  have hs := (sep_iff _).mp (hv (fun _ => .L)).sep
  have h := pass (t:=g.r) (fun _ => .L) (fun _ => .R) (fun _ => .M)
    (fun z => (play_quote μ hσ m hn (hv z)).const_mul n)
      (fun p => g.local_bound σ m hr hs p hn)
  rw [mul_left_comm (1-g.r),mul_left_comm g.r,← mul_add] at h
  have := le_of_mul_le_mul_left h (by positivity)
  simpa [Rail.pos, Function.comp_def,Rail.clock,coord, Train.ride]


lemma Train.local_convex {c : T.Train S} {U : Set ℝ} (h : c.Track U) :
    ConvexOn ℝ U (fun t => ticket μ σ m n (showAt (c.ride t))) := by
  refine convexOn_iff_forall_pos.mpr ⟨h.convex,?_⟩
  intro x hx y hy a b ha hb he
  obtain rfl : a = 1-b := by linarith
  refine Rail.ride_bound m μ hσ hn ⟨c,x,y,b⟩ (show b ∈ _ from ⟨hb,by linarith⟩) (fun z =>
    h.valid fun d => ?_)
  have hz := coord_mem (t:=b) ⟨hb.le,by linarith⟩ (z d)
  exact h.convex hx hy (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel ..)


end Truss

open Truss

lemma ticket_convex [NumberField K] {σ} (μ : Mean (Rep S v na k))
    (hσ : Mode σ v na k) (m : Mesh) (hn : 0 < n)
    {x y z : Config S K α} (hx : Interior x) (hy : Interior y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    ticket μ σ m n z ≤ (1-t)*ticket μ σ m n x + t*ticket μ σ m n y := by
  obtain ⟨T,p,q,r,rfl,rfl,rfl,h⟩ := represent hz
  obtain ⟨c,rfl,rfl,rfl⟩ := Train.lift h
  refine below_chord (f:=fun s => ticket μ σ m n (showAt (c.ride s))) (fun s hs => ?_) ht
  obtain ⟨U,o,u,g⟩ := c.track_nhds (c.interior_ride hx hy hs)
  exact ⟨U,o,u,c.local_convex m μ hσ hn g⟩
