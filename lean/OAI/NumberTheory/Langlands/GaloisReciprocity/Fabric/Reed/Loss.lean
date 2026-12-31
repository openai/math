module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Parity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.PanelModel
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Focus drain and leakage statistic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} {T : Tower B} (A : T.Atlas)

open Topology Filter

def drain : Filter (Profile T.K) :=
  A.label.source.focusing 1 1 ⊓
    𝓟 {f : Profile T.K | Continuous f ∧ ∃ q, Native q f}

theorem aims : A.label.source.Aims (drain A) (fun _ => 1) 1 id :=
  KernelSource.aims_const.mpr (tendsto_id'.mpr inf_le_left)

theorem pos : ∀ᶠ f in drain A, 0 < f.mass :=
  (aims A).mass_pos

theorem small [SecondCountableTopology T.K] {c : ℝ} (h : 0 < c) :
    ∀ᶠ f in drain A, f.mass ≤ c :=
  (aims A).mass.eventually (ge_mem_nhds h)

theorem drain_stage : ∀ᶠ f : Profile T.K in drain A, Continuous f ∧ ∃ q, Native q f :=
  mem_inf_of_right (mem_principal_self _)

theorem drain_le_thin : drain A ≤ Profile.thin T.K := by
  intro S
  rintro ⟨U,hU,c,hc,h⟩
  change ∀ᶠ f in drain A, f ∈ S
  filter_upwards [(aims A).support hU, (aims A).le hc] with f h₁ h₂
  exact h f (Profile.thin_one.mpr ⟨h₁,h₂⟩)

variable {A} [B.R.NeutralTensor] (r s : Reed A) {X : B.R.N}

def wt (f : Profile T.K) : ℝ :=
  if r.y = s.y then f.moment else f.mass

theorem wt_div :
    Tendsto (fun f => r.wt s f / f.mass) (drain A) (𝓝 1) := by
  by_cases e : r.y = s.y
  · simpa [wt,e] using (aims A).moment_div_mass
  · apply tendsto_const_nhds.congr'
    filter_upwards [pos A] with f hf
    simp [wt,e,hf.ne']

variable [A.Valid] (w : NNReal) (f D : Profile T.K)

/-- Distant vertical kernel. -/
abbrev gauze : (duo T).pred (A.tapeWire w) := A.kernel r.y w.prop f

abbrev net (X : B.R.N) := (duo T).ten.cyl X (r.gauze w f)

def sourcePan (x : r.Pan X) :=
  s.red D (r.stamp w x) ⊔ s.red D (r.net w f X)

abbrev targetPan (y : s.Pan X) :=
  s.M.cagePan (r.gauze w f) y

def loss (x : r.Pan X) (y : s.Pan X) : ℝ :=
  (r.targetPan s w f y).cost (s.M.cut (r.stamp w x))

def Dry (x : r.Pan X) (y : s.Pan X) : Prop :=
  Tendsto (fun f => r.loss s w f x y / f.mass) (drain A) (𝓝 0)

def Clean (x : r.Pan X) (y : s.Pan X) : Prop :=
  ∀ w : NNReal, (0 : ℝ) < w → r.Dry s w x y

class Leak : Prop where
  dry {X : B.R.N} {q G p} {x : r.Pan X} {y : s.Pan X}
    (h : r.Paired s q G p x y) : r.Clean s x y

class Score : Prop where
  eq {X : B.R.N} {q p} (hp : Native q p) {w : NNReal} (hw : p.mass < w)
    {x : r.Pan X} (hk : r.Local q x) (hx : r.slot p X ≤ x) :
    ∀ᶠ f in drain A, ∀ᶠ D in atTop,
      (r.sourcePan s w f D x).colen = r.wt s f * r.balance s x

variable [s.M.R.IsDense] [s.M.R.FormComplete]
  {D} {y : s.Pan X}

theorem loss_nonneg (x : r.Pan X) (hy : y.Bound) : 0 ≤ r.loss s w f x y :=
  (s.M.cagePan_bound hy _).cost_nonneg _

theorem red_net_le (hy : s.slot D X ≤ y) :
    s.red D (r.net w f X) ≤ r.targetPan s w f y := by
  have k := s.M.cagePan_eq hy (r.gauze w f)
  have l := s.M.widen_cyl (s.L.bound_slot D _) (r.gauze w f) X
  rw [Lines.slot,s.M.tenPan_panel_top] at l
  rw [targetPan,k, ← l]
  exact le_sup_left

theorem loss_eq (x : r.Pan X) (hy : s.slot D X ≤ y) :
    r.loss s w f x y = gap (s.red D (r.stamp w x)) (r.targetPan s w f y) :=
  (s.L.bound_slot D _).cost_eq
    ((s.L.slot_le_redSlot D _).trans (r.red_net_le s w f hy)) _

theorem loss_pan (x : r.Pan X) (hy : s.slot D X ≤ y) :
    r.loss s w f x y = gap (r.sourcePan s w f D x) (r.targetPan s w f y) := by
  rw [r.loss_eq s w f x hy, sourcePan, gap_eq, gap_eq, sup_assoc,
    sup_eq_right.mpr (r.red_net_le s w f hy)]

variable {r s w} {x : r.Pan X}

theorem dry_of_lt (hy : y.Bound)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ f in drain A, r.loss s w f x y / f.mass < ε) :
    r.Dry s w x y :=
  tendsto_order.2 ⟨fun _ he => Eventually.of_forall (fun f =>
    he.trans_le (div_nonneg (r.loss_nonneg s w f x hy) f.mass_nonneg)), h⟩

theorem dry_of_le (hy : y.Bound) {g : Profile T.K → ℝ}
    (hg : Tendsto g (drain A) (𝓝 0))
    (h : ∀ᶠ f in drain A, r.loss s w f x y / f.mass ≤ g f) :
    r.Dry s w x y :=
  dry_of_lt hy (fun _ he =>
    (h.and (hg.eventually (gt_mem_nhds he))).mono (fun _ h => h.1.trans_lt h.2))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
