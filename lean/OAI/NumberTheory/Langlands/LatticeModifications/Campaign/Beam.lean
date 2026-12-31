module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Flash

/-!
# Campaign into the deep

For a billed chord, use continuation on the limit to a sufficiently
large fixed depth. Only then apply secant extrapolation on a ball
even in prelimit, using just some uniform floor at the left end.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling
open Wall Scene

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P : Plaques J D}
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}


/-- Secant extrapolation using a strict upper measurement and
a (possibly rough) lower one. -/
lemma extrapolate (api : BallChordAPI) {u : C.Strings → ℝ} {x : C.Strings}
    {s a b M A : ℝ} (hs : 0 < s) (ha : s < a) (hb : a < b)
    (flat : C.FlatWS u (C.ball x s))
    (floor : ∀ y ∈ C.ball x a, M ≤ u y)
    (low : ∃ y ∈ C.ball x b, u y < M + A * (b-a))
    (r : ℝ) (hr : b ≤ r) :
    ∃ y ∈ C.ball x r, u y < M + A * (r-a) := by
  by_contra! high
  have pos : 0 < r-a := by linarith
  let t := (b-a) / (r-a)
  have e : t * (r-a) = b-a := div_mul_cancel₀ _ pos.ne'
  have tc : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩
  obtain ⟨y,m,lo⟩ := low
  have hit := api.chord hs ha (hb.trans_le hr) flat floor high tc y
  rw [show (1-t)*a+t*r=b by linarith] at hit
  linarith [hit m, congrArg (A * ·) e]

universe v
variable {I : Type v} {U : UFrame I}
variable {fam : I → Scene S F} {L : Lens C}
variable {h g : Sticker P C.Strings} {a : P.Stone} {δ : ℝ}

/-- A chord continuing arbitrarily deep in prelimit along any
centers agreeing through a fixed depth.
Only a strict enlargement of the slope. -/
theorem Dispatch.beam [RippleAPI.{v}] (api : BallChordAPI) [SMul J C.Strings]
    [IsTopologicalGroup J]
    {l : I → D} {bounded : Set D → Prop} {B : Booth P C.Strings}
    {A : Type} {M : DispatchList C.Strings D A}
    {c₀ ξ c d j t ν p : ℝ} {z : Flux fam C}
    (dis : Dispatch B bounded ξ c d j M)
    (ball : B.ball = C.ball)
    (follow : Following bounded U.ultra l a)
    (e : z.Stings U L h g a δ)
    (v : L.Steady c₀)
    (hh : h.Regular C.ball c₀) (gg : g.Regular C.ball c₀)
    (trap : L.Trap h)
    (shot : L.Shot B h g t δ ξ ν)
    (hc : 0 < c) (hc₀ : c₀ ≤ c) (hcd : c < d) (ht : 0 < t) (hv : 0 ≤ ν) (hp : t*j < p) :
    ∃ b, ∃ k : J, ∃ γ, Passage U.ultra l (M b) k γ ∧
    ∃ H T, ∀ᶠ i in U.f, ∀ x ∈ C.crossBall (fam i) (k • (M b).x) H, ∀ r ≥ H,
      ∃ y ∈ (fam i).ball x r, z.u i y < T + p*r := by
  obtain ⟨m,rip⟩ := e.ripples
  obtain ⟨K,vb⟩ := v.bounded
  obtain ⟨G,hb⟩ := hh.bounded
  obtain ⟨R,r₀,r₁⟩ : ∃ R > (0 : ℝ), G + K + t*j*R ≤ m + p*R := by
    let b := (G+K-m)/(p-t*j)
    obtain ⟨R,hR⟩ := exists_gt (max 0 b)
    refine ⟨_,(lt_of_le_of_lt (le_max_left ..) hR),?_⟩
    linarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp
      (show b < R from lt_of_le_of_lt (le_max_right ..) hR)]
  obtain ⟨b,k,γ,pass,y,_,_,x,hx,n,q,hq,lo⟩ :=
    dis.flare api ball follow e v hh gg trap shot hc hc₀ hcd ht hv r₀.le
  have hd := lt_add_of_pos_right d r₀
  let H := d+R
  refine ⟨_,_,_,pass,H,m-p*d,?_⟩
  filter_upwards [lo H, rip.flat hx c hc] with i hit ok x' hn r hr
  have near := (Scene.Near.symm n).crossNear.trans hn
  have less := near.mono (Shape.Depths.const_mono (hcd.trans hd).le)
  have box : (fam i).ball x' c = C.crossBall (fam i) x c := by
    ext z
    exact ⟨fun h => less.trans (Scene.Near.crossNear h),fun h => (less.symm.trans h).near⟩
  rw [show m-p*d+p*r = m+p*(r-d) by ring]
  apply extrapolate api hc hcd hd (box.symm ▸ ok.2) _ _ r hr
  · intro w hw
    apply ok.1
    rw [← box]
    exact (fam i).antitone_ball _ hcd.le hw
  · obtain ⟨w,hw,u⟩ := hit
    refine ⟨_,(near.symm.trans hw).near,?_⟩
    unfold Flux.charge at u
    have bd : h.atD y (M b).x ≤ G := (le_abs_self _).trans (hb ..)
    linarith [(abs_le.mp (vb (z.rep i w))).1]

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
