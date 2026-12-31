module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Directory
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Arrival

/-!
# Cashier's comparison; nominal versus buck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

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

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

/-- Positive currencies asymptotically equal. -/
structure Par (U : UFrame I) (x y : I → ℝ) : Prop where
  left (i) : 0 < x i
  right (i) : 0 < y i
  lim : Tendsto (fun i => x i/y i) U.f (𝓝 1)

namespace Par

omit [GenericKit] [VelocityKit] [Serre.Available]

variable {r₁ r₂ r₃ : I → ℝ}

lemma symm (h : Par U r₁ r₂) : Par U r₂ r₁ :=
  ⟨h.right, h.left, by simpa [Pi.inv_def] using h.lim.inv₀ one_ne_zero⟩

lemma trans (h : Par U r₁ r₂) (g : Par U r₂ r₃) : Par U r₁ r₃ := by
  refine ⟨h.left, g.right, ?_⟩
  have l := h.lim.mul g.lim
  rw [mul_one] at l
  refine l.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← mul_div_assoc, div_mul_cancel₀ _ (h.right i).ne']

lemma discount (h : Par U r₁ r₂) {a} (ha : 1 < a) :
    ∀ᶠ i in U.f, r₁ i ≤ a * r₂ i := by
  filter_upwards [h.lim.eventually (gt_mem_nhds ha)] with i hi
  exact ((div_lt_iff₀ (h.right i)).mp hi).le

lemma quotient {a b c x y : I → ℝ} (h : Par U a x) (g : Par U b y)
    (hc : ∀ i, a i = b i * c i) :
    Par U c (fun i => x i / y i) := by
  have eq (i) : c i = a i / b i := by
    rw [hc, mul_comm, mul_div_cancel_right₀ _ (g.left i).ne']
  refine ⟨fun i => eq i ▸ div_pos (h.left i) (g.left i),
    fun i => div_pos (h.right i) (g.right i), ?_⟩
  have l := h.lim.div g.lim one_ne_zero
  rw [div_one] at l
  refine l.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Pi.div_apply]
  rw [eq]
  ring

end Par

def Role.nominal (X : Role U r) (b : Audio f C P v) (c : Cast Z) (i) :=
  (X.aerial b).unit i * (X.rate * c.purse r i)

lemma Role.Dress.par [U.CI] (pier : Pier.{u} f l)
    (dr : X.Dress N c) (nz : Z.Nonempty) :
    Par U (X.buck b) (X.nominal b c) where
  left := X.buck_pos b
  right i := mul_pos (Aerial.unit_pos ..) (mul_pos X.rate_pos (dr.purse_pos _))
  lim := by
    have l := (dr.revenue pier b nz).div_const X.rate
    rw [div_self X.rate_pos.ne'] at l
    simpa only [nominal, ← div_div, mul_comm X.rate] using l

/-- Total share step supplied to this role at one sticker. -/
def Theater.portion (h : Theater N v) (t : d.Turn) (c : Cast Z) (i) :=
  ∏ k, (h.hall k).share t (c.lead k) i

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Theater.portion_pos (lead : h.Admits h.leads) (ad : h.Admits c)
    (t : d.Turn) (i) :
    0 < h.portion t c i :=
  Finset.prod_pos fun k _ => Hall.share_pos (lead k) (ad k) t i

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Theater.payout (ad : h.Admits c) (t : d.Turn) (i) :
    c.purse r i * h.portion t c i =
      t.packet.size * h.grain d i := by
  unfold portion Hall.share
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, t.fraction_pow]
  change _ * ((_ * h.leads.purse r i) / c.purse r i) = _
  rw [mul_div_cancel₀ _ (Theater.purse_pos ad i).ne']
  unfold Theater.grain Day.grain
  ring

lemma Day.Turn.portion_eq (t : d.Turn) (ad : h.Admits c) (i) :
    (t.piece b X N c).unit i * ((t.piece b X N c).amount * h.grain d i) =
      X.nominal b c i * h.portion t c i := by
  change (X.aerial b).unit i * (X.rate * t.packet.size * _) = _
  rw [nominal, mul_assoc (X.aerial b |>.unit i) (X.rate * _),
    mul_assoc X.rate (c.purse r i), Theater.payout ad]
  ring

omit [Serre.Available] in
lemma Day.ticket (d : Day Z (Ax S)) (c : Cast Z) (i) :
    X.nominal b c i =
      (X.aerial b).unit i *
      ((X.rate * d.fast.size) * d.grain r c i) *
      d.Q.mult (Fintype.card (Ax S)) := by
  calc
    _ = (X.aerial b).unit i * X.rate * (d.grain r c i * d.interest) := by
      rw [Day.grain, div_mul_cancel₀ _ d.interest_pos.ne', mul_assoc]
      rfl
    _ = _ := by rw [d.interest_eq]; ring

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
