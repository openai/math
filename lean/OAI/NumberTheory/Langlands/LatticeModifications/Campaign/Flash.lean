module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Long
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.RippleUse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordAPI.BallChord

/-!
# A flash on the tracer

Flux turns prelimit failed coverage into a static flash. For ordinary
finite widths we may continue any billed chord to the billed depth
**on the limit itself**; this avoids tracking any triangle of
prelimit finite secants through sampler continuation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling
open Wall Scene

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P : Plaques J D}
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}


universe v
variable {I : Type v} {U : UFrame I}
variable {fam : I → Scene S F} {L : Lens C}
variable {h g : Sticker P C.Strings} {a : P.Stone} {δ : ℝ}

/-- Data for a flux. `rep` just draws a stand-in point of the limit scene
(possibly unimaginably deep; `rep` accurate to any fixed precision eventually). -/
structure Flux (fam : I → Scene S F) (C : Scene S F) where
  rep : ∀ i, (fam i).Strings → C.Strings
  u : ∀ i, (fam i).Strings → ℝ
  trace : Set C.Strings

namespace Flux

def charge (z : Flux fam C) (L : Lens C) (i : I) (x : (fam i).Strings) :=
  z.u i x + L.V (z.rep i x)

/-- Looks like a challenge on prelimit readings. `ripples` gives
curvature and a priori bounds. For ordinary widths use trace = all.

`floor`: comparator available to arbitrary precision on some
deep cross-balls. `low`: an anchor witnessing failure.
`a` already the limit label — just a convention here,
not an assumption that labels weren't moving. -/
structure Stings (z : Flux fam C) (U : UFrame I) (L : Lens C)
    (h g : Sticker P C.Strings) (a : P.Stone) (δ : ℝ) : Prop where
  close (d : ℝ) : ∀ᶠ i in U.f, ∀ y, CrossNear (.const d) (z.rep i y) y
  ripples : ∃ M, C.Ripple U fam L.b M L.w z.u z.trace
  floor : ∀ x ∈ z.trace, ∀ ε > 0, ∃ d, ∀ᶠ i in U.f, ∀ y ∈ C.crossBall (fam i) x d,
    max (g a x) 0 ≤ z.charge L i y + ε
  low : ∃ x ∈ z.trace, ∃ s > 0, VG F.K s ∧ ∃ δ' > δ,
    ∀ᶠ i in U.f, ∃ y ∈ C.crossBall (fam i) x s,
      0 < h a (z.rep i y) ∧ z.charge L i y < h a (z.rep i y) - δ'

def rise (z : Flux fam C) (U : UFrame I) : C.Strings → EReal :=
  C.rise U fam z.trace z.u

namespace Stings

variable {z : Flux fam C} (e : z.Stings U L h g a δ)
include e

lemma finite (x : C.Strings) : z.rise U x ≠ ⊥ := by
  obtain ⟨m,r⟩ := e.ripples
  exact ((show (⊥ : EReal) < ↑m from by simp).trans_le (r.bound x)).ne'

lemma wavy [RippleAPI.{v}] : C.Wavy L.b L.w (z.rise U) :=
  let ⟨_,r⟩ := e.ripples
  r.wavy

variable {M c₀ : ℝ}

lemma witness (l : L.Steady c₀) {x : C.Strings} {t : ℝ}
    (high : t ≤ M + L.V x)
    (low : L.fuse (z.rise U) M x < t) (d : ℝ) :
    x ∈ z.trace ∧ ∀ᶠ i in U.f, ∃ y ∈ C.crossBall (fam i) x d, z.charge L i y < t := by
  unfold Lens.fuse at low
  rcases (clip_lt (e.finite x)).mp (lt_sub_iff_add_lt.mpr low) with hi | hi
  · exact ((sub_le_iff_le_add.mpr high).not_gt hi).elim
  have hx : x ∈ z.trace := by
    by_contra w
    have : z.rise U x = ⊤ := rise_top w
    rw [this] at hi
    exact not_top_lt hi
  refine ⟨hx,?_⟩
  rw [Flux.rise,rise_eq hx] at hi
  filter_upwards [Drift.witness hi (max d c₀), e.close c₀] with i hw cl
  obtain ⟨y,hn,u⟩ := hw
  change CrossNear _ _ _ at hn
  refine ⟨y,hn.mono (Shape.Depths.const_mono (le_max_left ..)),?_⟩
  have n := hn.mono (Shape.Depths.const_mono (le_max_right ..))
  rw [charge,l.plateau x _ (n.trans (cl y).symm).near]
  exact lt_sub_iff_add_lt.mp u

lemma challenged [RippleAPI.{v}] (l : L.Steady c₀)
    (cap : ∀ x, max (g a x) 0 ≤ M + L.V x)
    (trap : L.Trap h)
    (plateau : h.Plateau C.ball c₀) :
    Challenge (h a) (g a) (L.fuse (z.rise U) M) δ := by
  constructor
  · intro x
    by_contra! low
    obtain ⟨t,h₁,h₂⟩ := exists_between low
    have hi := h₂.le.trans (cap x)
    obtain ⟨d,fd⟩ := e.floor x (e.witness l hi h₁ 0).1 _ (sub_pos.mpr h₂)
    obtain ⟨i,fi,y,hy,contra⟩ := (fd.and (e.witness l hi h₁ d).2).exists
    linarith [fi y hy]
  by_contra! dry
  obtain ⟨x,hx,s,hs,vg,d,hd,fails⟩ := e.low
  obtain ⟨_,r⟩ := e.ripples
  obtain ⟨B,p,⟨s',hs',ir⟩,⟨k,hk,sat⟩,book⟩ := trap a x s hs vg
  have failed : ∀ᶠ i in U.f, ∃ y,
      z.rep i y ∈ B ∧ CrossNear (.const k) (z.rep i y) y ∧
      z.charge L i y < h a (z.rep i y) - d := by
    filter_upwards [fails,e.close s,e.close k] with i f cl cl'
    obtain ⟨y,hn,hp,hy⟩ := f
    exact ⟨_, p _ (CrossNear.trans hn (cl y).symm).near hp, cl' y, hy⟩
  have ne : B.Nonempty := let ⟨_,_,m,_⟩ := failed.exists; ⟨_,m⟩
  have ht : (C.drift U fam).Traces B (fun y => h a y - L.V y)
      (fun i b => h a (z.rep i b) - L.V (z.rep i b)) := by
    intro ε hε
    refine ⟨c₀,?_⟩
    filter_upwards [e.close c₀] with i cl y _ b hn
    change CrossNear _ _ _ at hn
    have n := (hn.trans (cl b).symm).near
    rw [l.plateau y _ n,plateau _ y _ n,sub_self,abs_zero]
    exact hε.le
  have track := RippleAPI.booklet r hk sat
    (ir.trans <| r.tracer.ball hx s' hs') (book ne) ht
  have bound (y : C.Strings) :
      ((-δ + (h a y - L.V y) : ℝ) : EReal) ≤ z.rise U y := by
    have g := dry y
    unfold Lens.fuse at g
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (clip_le_self (m := M) (e.finite y))
  obtain ⟨i,f,y,m,n,contra⟩ := ((track.bound (neg_lt_neg hd) (fun y _ => bound y)).and failed).exists
  have u := f y (mem_iUnion₂.mpr ⟨_,m,n⟩)
  unfold charge at contra
  linarith

end Stings
end Flux

namespace Lens

/-- Long chords of a fused wave. -/
lemma Steady.concave
    (api : BallChordAPI) {c₀ c : ℝ} (l : L.Steady c₀)
    (hc : 0 < c) (hc₀ : c₀ ≤ c)
    {W : C.Strings → EReal} (w : C.Wavy L.b L.w W) (M : ℝ) (x : C.Strings)
    (low : ∀ y, 0 ≤ L.fuse W M y) :
    ConcaveOn ℝ (Ici c) (fun r => sInf (L.fuse W M '' C.ball x r)) := by
  let p := L.fuse W M
  let f r := sInf (p '' C.ball x r)
  have eq (r) (hr : c ≤ r) (y) (hy : y ∈ C.ball x r) :
      p y = clip M (W y) + L.V x := by
    have n := C.antitone_ball x (hc₀.trans hr) hy
    exact congrArg _ (l.plateau x _ n)
  have floor (r) (hr : c ≤ r) (y) (hy : y ∈ C.ball x r) :
      f r - L.V x ≤ clip M (W y) := by
    rw [sub_le_iff_le_add,← eq r hr y hy]
    apply csInf_le _ (mem_image_of_mem _ hy)
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact low _
  refine ⟨convex_Ici _,?_⟩
  intro a ha b hb s t hs ht hst
  change s*f a + t*f b ≤ f (s*a+t*b)
  change c ≤ a at ha
  change c ≤ b at hb
  wlog hab : a ≤ b generalizing a b s t
  · rw [add_comm,add_comm (s*a)]
    exact this ht hs ((add_comm ..).trans hst) hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab
  · simp [← add_mul,hst]
  obtain rfl : s = 1-t := by linarith
  have hr : c ≤ (1-t)*a+t*b := by nlinarith
  apply le_csInf ⟨_,mem_image_of_mem p (C.mem_ball x _)⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [eq _ hr y hy]
  have g := api.chord (half_pos hc) (a := a) (by linarith) hab
    (api.clip l.harbor w M _) (floor a ha) (floor b hb) ⟨ht,by linarith⟩ y hy
  linarith

end Lens

open Flux

/-- For any requested extra depth, reach an active bill.
Uses the static chord continuation all the way to requested depth. -/
theorem Dispatch.flare [RippleAPI.{v}] (api : BallChordAPI) [SMul J C.Strings]
    [IsTopologicalGroup J]
    {l : I → D} {bounded : Set D → Prop} {B : Booth P C.Strings}
    {A : Type} {M : DispatchList C.Strings D A}
    {c₀ ξ c d j t ν r : ℝ} {z : Flux fam C}
    (dis : Dispatch B bounded ξ c d j M)
    (ball : B.ball = C.ball)
    (follow : Following bounded U.ultra l a)
    (e : z.Stings U L h g a δ)
    (v : L.Steady c₀)
    (hh : h.Regular C.ball c₀) (gg : g.Regular C.ball c₀)
    (trap : L.Trap h)
    (shot : L.Shot B h g t δ ξ ν)
    (hc : 0 < c) (hc₀ : c₀ ≤ c) (hcd : c < d) (ht : 0 < t) (hv : 0 ≤ ν) (hr : 0 ≤ r) :
    ∃ b, ∃ k : J, ∃ γ, Passage U.ultra l (M b) k γ ∧
    ∃ y ∈ (M b).sel, h.atD y (M b).x > max (g.atD y (M b).x) 0 ∧
      (∃ x ∈ z.trace, x ∈ C.ball (k • (M b).x) (d+r) ∧
        ∃ q < h.atD y (M b).x - ν + t*j*r,
          ∀ D, ∀ᶠ i in U.f, ∃ w ∈ C.crossBall (fam i) x D, z.charge L i w < q) := by
  obtain ⟨K₁,u⟩ := hh.bounded
  obtain ⟨K₂,w⟩ := gg.bounded
  obtain ⟨K₃,vb⟩ := v.bounded
  let H := max K₁ (max K₂ 0)
  let m := H + |t*j*r| + K₃
  have u' (a x) : h a x ≤ H := ((le_abs_self _).trans (u a x)).trans (le_max_left ..)
  have m₀ (x) : H + |t*j*r| ≤ m + L.V x := by
    dsimp only [m]; linarith [(abs_le.mp (vb x)).1]
  have big (x) : max (h a x) (max (g a x) 0) ≤ m + L.V x := by
    apply le_trans _ ((le_add_of_nonneg_right (abs_nonneg _)).trans (m₀ x))
    exact max_le_max ((le_abs_self _).trans (u _ _)) (max_le_max ((le_abs_self _).trans (w _ _)) le_rfl)
  have ch := e.challenged v (fun x => (le_max_right ..).trans (big x)) trap
    (hh.plateau c₀ le_rfl)
  have ad := shot a _ m e.wavy big ch
  rw [← ball] at hh gg
  have len : Lengthy B a (L.fuse (z.rise U) m) c := by
    intro x _
    rw [ball]
    exact v.concave api hc hc₀ e.wavy m x fun y => (le_max_right ..).trans (ch.floor y)
  obtain ⟨b,k,γ,pass,y,mem,pos,x,hx,lo⟩ := dis.travel follow ch.floor ht ad hv len hh gg
    (by rw [ball]; exact fun x _ _ => ⟨_,C.mem_ball x _⟩) hc₀ hcd hr
  rw [ball] at hx
  obtain ⟨q,hq,hq'⟩ := exists_between lo
  have high : q ≤ m + L.V x :=
    calc
      _ ≤ _ := hq'.le
      _ ≤ H + |t*j*r| := add_le_add ((sub_le_self _ hv).trans (u' ..)) (le_abs_self _)
      _ ≤ _ := m₀ x
  exact ⟨_,_,_,pass,_,mem,pos,_,(e.witness v high hq 0).1,hx,
    _,hq', fun d => (e.witness v high hq d).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
