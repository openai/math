module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Tie

/-!
# Composing tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

variable (yoke : Yoke X Z)

variable {lT : yoke.c.left.Tickets b (h.restrict yoke.lmem).Seat}
    {rT : yoke.c.right.Tickets b (h.restrict yoke.rmem).Seat}
    {T : X.Tickets b h.Seat}
    {lp : Pitcher (h.restrict yoke.lmem).Seat} {rp : Pitcher (h.restrict yoke.rmem).Seat}
    {p' : Pitcher h.Seat}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma amount {ε δ a b x y c d u v w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ≤ δ * (w * a)) (hv : v ≤ δ * (w * b))
    (hδ : 0 ≤ δ) (hd : δ * (c+d) ≤ ε)
    (xc : x ≤ a*c) (yd : y ≤ b*d) :
    u*y + x*v ≤ ε * (w*(a*b)) := by
  calc
    _ ≤ (δ*(w*a))*(b*d) + (a*c)*(δ*(w*b)) :=
      add_le_add (mul_le_mul hu yd hy (by positivity))
        ((mul_le_mul_of_nonneg_left hv hx).trans
          (mul_le_mul_of_nonneg_right xc (by positivity)))
    _ = (δ*(c+d)) * (w*(a*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

variable [U.CI]

lemma tied_gilt (tie : yoke.Tied D lT rT T)
    (gl : Fire D (c.restrict yoke.lmem) lp lT)
    (gr : Fire D (c.restrict yoke.rmem) rp rT) :
    X.Gilt b D.H (X.board b N 0 h.z D.H) T := by
  obtain ⟨x, ex, ⟨_, rx⟩, hx⟩ := gl.gilt
  obtain ⟨y, ey, ⟨_, ry⟩, hy⟩ := gr.gilt
  rw [yoke.duo b N gl.mint.toReady gr.mint.toReady
    (N.goodCone.toWing h.center), Aerial.Pairing.duo_nonneg _ D.Hpos.le]

  refine ⟨_, (yoke.pairing b).shows_raw rx ry ex ey,
    ⟨_, (yoke.pairing b).raw_rated rx ry⟩, fun ε he => ?_⟩
  have hp := one_pos.trans D.pad_gt
  let d := yoke.c.left.price D.pad 0 + yoke.c.right.price D.pad 0
  have dp : 0 < d := add_pos (price_pos _ hp _) (price_pos _ hp _)
  have dp' := div_pos he dp
  filter_upwards [tie, gl.vote, gr.vote, hx _ dp', hy _ dp', rx, ry] with i hi vl vr xl xr hx hy s
  let l := h.localize yoke.lmem i s
  let r := h.localize yoke.rmem i s
  rw [hi, yoke.c.buck]
  refine (gap_enamel _ (v.W_pos i).le ((vl l).killed ..) ((vr r).killed ..)
    hx.killed hy.killed).trans ?_
  refine amount (rate_nonneg _) (rate_nonneg _) (v.width_pos i).le
    (buck_pos ..).le (buck_pos ..).le (xl l) (xr r) dp'.le
    (c := yoke.c.left.price D.pad 0) (d := yoke.c.right.price D.pad 0) (div_mul_cancel₀ ε dp.ne').le ?_ ?_
  · rw [← face_eq]
    exact (vl l).budget _ _ (face_pos _ _ hp _ _).le
  · rw [← face_eq]
    exact (vr r).budget _ _ (face_pos _ _ hp _ _).le

lemma fire
    (nl : yoke.L.Nonempty) (ord : ∀ i ∈ yoke.L, ∀ k ∈ yoke.R, i < k)
    (stall : X.Stall N) (m : X.Mint b N)
    (tie : yoke.Tied D lT rT T)
    (pitchL : ∀ i s a, a ∈ yoke.c.left.A → lp i (h.localize yoke.lmem i s) a = p' i s a)
    (pitchR : ∀ i s a, a ∈ yoke.c.right.A → rp i (h.localize yoke.rmem i s) a = p' i s a)
    (gl : Fire D (c.restrict yoke.lmem) lp lT)
    (gr : Fire D (c.restrict yoke.rmem) rp rT) :
    Fire D c p' T where
  stall := stall
  mint := m
  vote := yoke.tied_vote gl.vote gr.vote pitchL pitchR tie
  gilt := yoke.tied_gilt tie gl gr
  run w _ _ floor lit :=
    yoke.crossRide m gl.mint gr.mint floor.le nl ord w
      (yoke.tied_zip gl.vote gr.vote tie ..)
      (gl.run _ floor (lit.restrict _))
      (gr.run _ floor (lit.restrict _))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
