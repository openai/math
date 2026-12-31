module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Latch

/-!
# Instruments for a grille crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Plinth Station

variable {X : Role U r} {b : Audio f C P v}
  {G : N.Grille} {z : Dance S} {w : I → Dance S} {s : Tint} {j : ArchFiber S I}
  {B E H T : ℝ}

/-- Fees and normal band geometry of one crossing. -/
structure Course (ι : Type) [Fintype ι] (η B T H E : ℝ) where
  γ : ι → ℝ
  u : ℝ
  δ : ℝ
  shape : 0 ≤ γ
  u_pos : 0 < u
  δ_pos : 0 < δ
  center : 0 ≤ B
  BT : B ≤ T
  TH : T ≤ H
  safe : B ≤ E-(H-T)

namespace Course

omit [GenericKit] [VelocityKit]

variable {ι : Type} [Fintype ι] {η : ℝ} (c : Course ι η B T H E)

/-- Grid size A usable for lag ascent with far duration f. -/
def Enough (A f : ℝ) :=
  0 < A ∧ ∃ ρ, 0 < ρ ∧ ρ < f ∧
    T < B + ρ/f*(E-(H-T)-B) ∧
    B + c.δ*η + (c.u + (Fintype.card ι + (1 : ℝ))*c.δ) * (η + ρ/A) < T

def rises := B + c.δ * η
def above (i : ι) := B + η * c.γ i
def below := B - η * ((∑ i, c.γ i) + c.u)

end Course

variable {η : ℝ} (c : Course (S.clock.Osc) η B T H E)

/-- Every arm at each net point has a lamp, using a suitable subgrid there. -/
def Flares (G : N.Grille) (w : I → Dance S) (s : Tint)
    (x : (X.aerial b).Frames v) :=
  ∀ j, X.Resides N j → ∃ q A far, Grille.Size U v.width w q A ∧ c.Enough A far ∧
    ∀ n, Toothy U q n → ∃ top, X.hit b N s top j (G.arm w n far) E ∧
      ∀ᶠ i in U.f, crop (v.width i * H) (top i) ≤ x i

variable {c} {x y' : (X.aerial b).Frames v}
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

/-- Given a wall that pays at the center and the neighboring towers,
advance past the center by including lowered tags. -/
lemma Flares.advance
    (live : Live f U N v.width z η G) (hw : ∀ᶠ i in U.f, w i ∈ N.cone)
    (ok : S.OkLie) (visit : X.Visit N)
    (hx : Flares c G w s x)
    (base : X.snug b s y' (N.jobs r X.A v.width z) B)
    (up : ∀ i, X.snug b s y' (N.jobs r X.A v.width (rise z η i)) (c.above i))
    (lo : X.snug b s y' (N.jobs r X.A v.width (dip z η)) c.below) :
    X.snug b s (fun i => dunk (v.width i * (H-T)) (x i) ⊔ y' i)
      (N.jobs r X.A v.width z) c.rises := by
  simp_rw [← bay_tower, snug_bay] at base up lo ⊢
  intro j hj
  have gate (a') := live.fire _
    (X.reel b N s a' j visit.active visit.slots (hj.valid visit.good ok)) w hw
  obtain ⟨q, A, far, size, ⟨ap, ρ, rp, short, reach, fee⟩, use⟩ := hx j hj
  refine (gate _).opens q A ap size c.γ c.u B c.δ ρ T c.shape c.u_pos c.center
    c.δ_pos rp fee
    (hit_grow (base j hj) (.of_forall fun _ => le_sup_right))
    (fun i => hit_grow (up i j hj) (.of_forall fun _ => le_sup_right))
    (hit_grow (lo j hj) (.of_forall fun _ => le_sup_right))
    (hit_teeth fun n hn => ?_)
  obtain ⟨top, far_hit, e⟩ := use n hn
  let wall i := crop (v.width i * B) (y' i) ⊔ dunk (v.width i * (H-T)) (top i)
  have h := (gate wall).reaches n far ρ B (E-(H-T)) T rp short c.center c.safe reach
    (hit_grow (hit_crop (base j hj) c.center) (.of_forall fun _ => le_sup_left))
    (hit_grow (hit_dunk far_hit (sub_nonneg.mpr c.TH)) (.of_forall fun _ => le_sup_right))
  have tp := c.center.trans c.BT
  refine hit_grow (hit_crop h tp) ?_
  filter_upwards [e] with i hi
  simp only [wall]
  have p := (v.width_pos i).le
  rw [crop_sup _ _ ((crop_killed _ _).mono (mul_le_mul_of_nonneg_left c.BT p)),
    ← dunk_crop (mul_nonneg p tp) (mul_nonneg p (sub_nonneg.mpr c.TH)),
    show v.width i * T + v.width i * (H-T) = v.width i * H by ring]
  exact sup_le ((crop_le ..).trans le_sup_right) ((dunk_mono _ hi).trans le_sup_left)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
