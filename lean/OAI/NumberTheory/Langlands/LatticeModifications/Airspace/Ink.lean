module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Marker
public import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-!
# Inking a coupon

Vertical-fee representative `d` promoted (`flag`) to include yaw;
`sticker` is its full sticker. In the raw pair it reads a coupon
whenever `d` represents the fee in that pair. This applies at marked
joint imprints with either leg, uniformly over the region.
Passing to Stone labels costs nothing in the uniform bound needed to
light the sticker, by realizing each pair of strings at each
diagram label.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Scene Campaign Filter _root_.Topology FieldSetup.Scope AG Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  (a : Airspace s) (P : Dome (l.imprint hΩ) a.fan) (n : ℕ)

/-- Fee priced at `b` on every mark. -/
def flat (b : ℝ) : P.Fees :=
  (b / (a.season 0).L) • VDivR.scalar _

def advance (j : ℝ) : ℝ := j * ((yaw n : ℝ) * a.depth n)

def flag (j : ℝ) (d : P.Fees) : P.Fees :=
  d + a.flat P (a.advance n j)

def sticker (j : ℝ) (d : P.Fees) :=
  P.marker (a.season n) j (a.flag P n j d)

@[simp] lemma cl_flat (b) : P.M.cl (a.flat P b) = 0 := by
  rw [flat,map_smul,P.M.cl_scalar,smul_zero]

@[simp] lemma cl_flag (j d) : P.M.cl (a.flag P n j d) = P.M.cl d := by
  rw [flag,map_add,a.cl_flat P,add_zero]

/-- Daily calibration, independent of the particular station. -/
structure Card : Prop where
  valid : a.Valid
  stationary : P.Stationary (a.season n)

def Inks (d : P.Fees) (f : s.Pair → ℝ) : Prop :=
  letI := (l.imprint hΩ).action
  ∀ (z : l.Imprint Ω) (x : s.Pair), z.left () = x.1.label → z.right () = x.2.label →
    a.pair x ∈ (a.season n).here →
    P.survey (a.season n) ((l.imprint hΩ).plaques.diagram z) (a.pair x) d = f x

lemma inks_zero : a.Inks P n 0 0 := fun _ _ _ _ _ => map_zero _

lemma realize (ha : a.Valid) (z : l.Imprint Ω) (y : a.scene.duo.Strings) :
    ∃ x : s.Pair, z.left () = x.1.label ∧ z.right () = x.2.label ∧ a.pair x = y := by
  have u := (Quake.ordinary_complete ha.sane.ordinary false).2
  obtain ⟨x,hx⟩ := u ⟨y (false,()),z.left ()⟩
  obtain ⟨w,hw⟩ := u ⟨y (true,()),z.right ()⟩
  refine ⟨(x,w),congrArg Quake.Site.label hx.symm,congrArg Quake.Site.label hw.symm,?_⟩
  apply funext
  rintro ⟨_|_, ⟨⟩⟩
  · exact congrArg Quake.Site.string hx
  · exact congrArg Quake.Site.string hw

variable {a P n} {j : ℝ} {d : P.Fees} {f : s.Pair → ℝ}

namespace Card

variable (c : a.Card P n)
include c

lemma survey_flat (b z) {x} (hx : x ∈ (a.season n).here) :
    P.survey (a.season n) z x (a.flat P b) = b := by
  have h : 0 < (a.season n).L :=
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr c.valid.nonzero) c.valid.small)
  rw [flat,map_smul,c.stationary.scalar z x hx]
  exact div_mul_cancel₀ b h.ne'

lemma survey_flag (j d z) {x} (hx : x ∈ (a.season n).here) :
    P.survey (a.season n) z x (a.flag P n j d) =
    P.survey (a.season n) z x d + a.advance n j := by
  rw [flag,map_add,c.survey_flat _ _ hx]

lemma sticker_here (j d z) {x} (hx : x ∈ (a.season n).here) :
    a.sticker P n j d z x =
    j*((yaw n : ℝ)*a.depth n - (a.season n).shortfall x) + P.survey (a.season n) z x d := by
  rw [sticker,P.marker_here _ _ _ _ hx,Dome.fare,c.survey_flag _ _ _ hx,advance]
  ring

lemma quote_here (j) (h : a.Inks P n d f)
    {z : l.Imprint Ω} {x : s.Pair} (L : z.left () = x.1.label) (R : z.right () = x.2.label)
    (hx : a.pair x ∈ (a.season n).here) :
    letI := (l.imprint hΩ).action
    (a.sticker P n j d).atD z (a.pair x) =
      j*((yaw n : ℝ)*a.depth n - (a.season n).shortfall (a.pair x)) + f x := by
  let := (l.imprint hΩ).action
  rw [Sticker.atD,c.sticker_here _ _ _ hx,h z x L R hx]

lemma survey_range (h : a.Inks P n d f) (z) {x} (hx : x ∈ (a.season n).here) :
    ∃ y, a.holds n Ω y ∧ P.survey (a.season n) z x d = f y := by
  let := (l.imprint hΩ).action
  have freq := mem_closure_iff_frequently.mp
    ((l.imprint hΩ).plaques.denseRange_diagram z)
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := (freq.and_eventually (c.stationary.stone z (mate x false))).exists
  have eq := hb x hx ⟨1,zero_lt_one,Near.refl _ _⟩
  obtain ⟨y,L,R,rfl⟩ := a.realize c.valid b x
  rw [← eq]
  refine ⟨y,⟨⟨b.g (),b.mem,?_⟩,hx⟩,h b y L R hx⟩
  rw [← R,← L]
  rfl

end Card

variable (a n j) in
structure Light (b : ℝ) : Prop where
  pos : 0 < j
  lower : j * (a.season n).radius + b ≤ a.advance n j
  upper : a.advance n j + b + 1 ≤ j * a.depth n

lemma Card.margin {b : ℝ} (c : a.Card P n) (h : a.Inks P n d f)
    (bd : ∀ y, a.holds n Ω y → |f y| ≤ b) (l : a.Light n j b) :
    P.Margin (a.season n) j (a.flag P n j d) where
  pos := l.pos
  range z x hx := by
    obtain ⟨y,hy,e⟩ := c.survey_range h z hx
    rw [c.survey_flag _ _ _ hx,e]
    obtain ⟨hy',hy''⟩ := abs_le.mp (bd y hy)
    constructor
    · linarith [l.lower]
    · change _ ≤ j * a.depth n - 1
      linarith [l.upper]

lemma Valid.light (ha : a.Valid) {j₀ : ℝ} (hj₀ : 0 < j₀) (b : ℝ) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 j₀, a.Light q.1 q.2 b := by
  have x := (@tendsto_snd _ _ (atTop : Filter ℕ) (𝓝 j₀))
  have low : Tendsto (fun q : ℕ × ℝ => a.advance q.1 q.2 - q.2 * a.spanR)
      (atTop ×ˢ 𝓝 j₀) atTop := by
    simp only [sub_eq_add_neg]
    exact (x.pos_mul_atTop hj₀ (ha.yaw_depth_tendsto.comp tendsto_fst)).atTop_add
      (x.mul_const _).neg
  have high : Tendsto (fun q : ℕ × ℝ => q.2 * ((1 - (yaw q.1 : ℝ))*a.depth q.1))
      (atTop ×ˢ 𝓝 j₀) atTop :=
    x.pos_mul_atTop hj₀ (ha.margin_tendsto.comp tendsto_fst)
  filter_upwards [low.eventually (eventually_ge_atTop b),
    high.eventually (eventually_ge_atTop (b+1)), x.eventually (lt_mem_nhds hj₀)]
    with q l u h
  refine ⟨h, ?_, ?_⟩
  · exact (le_sub_iff_add_le'.mp l)
  · unfold advance
    linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
