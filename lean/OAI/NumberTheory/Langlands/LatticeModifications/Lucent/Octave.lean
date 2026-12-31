module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Frets
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Smooth

/-!
# Chord overlap at differentiable sampling points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


section
variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]

/-- Off-center overlap bounded by midpoint error even after throwing
away any fixed denominator. Uses the beam switch with that denominator
enlarged on one side. -/
lemma collision (x y : Beam α) (z w : α)
    (h : ∀ t, z ≤ x t ⊔ y (-t)) :
    gap ((x 0 ⊔ (z ⊔ w)) ⊓ (y 0 ⊔ (z ⊔ w))) (z ⊔ w) ≤
      (gap (x 0) w - gap z w) + (gap (y 0) w - gap z w) := by
  have hx := x.switch y z (x 0 ⊔ w) one_pos one_pos fun t _ => by
    rw [neg_one_mul, one_mul, ← sup_assoc, sup_comm (y _)]
    exact (h t).trans le_sup_left
  rw [one_mul, one_mul, ← sup_assoc, sup_idem, sup_left_comm z] at hx
  have hy := y.switch x z w one_pos one_pos fun t _ => by
    rw [neg_one_mul, one_mul, ← sup_assoc]
    exact (show z ≤ x (-t) ⊔ y t by simpa using h (-t)).trans le_sup_left
  rw [one_mul, one_mul] at hy
  have id (a) : gap a w - gap z w = gap a (z ⊔ w) - gap z (a ⊔ w) := by
    simp only [gap_eq, sup_left_comm a z]
    ring
  rw [id, id]

  have eq (a b c : α) : gap ((a ⊔ c) ⊓ (b ⊔ c)) c = gap b c - gap b (a ⊔ c) := by
    rw [gap_eq, gap_eq, gap_eq, sup_eq_left.mpr (le_inf le_sup_right le_sup_right)]
    have k := rk_sup_add_rk_inf (a ⊔ c) (b ⊔ c)
    rw [sup_left_comm, sup_eq_left.mpr le_sup_right] at k
    linarith
  rw [eq]
  linarith

end

open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}

namespace Spot
variable (x : Spot o X B) (g : x.Row)

/-- Price in the quotient by `g`, using the common sampling height. -/
def proper (p : (ι → ℝ) × ℝ) := gap (x.live p.1 (p.2 * B)) g

def Good (p : (ι → ℝ) × ℝ) := p.1 ∈ K → DifferentiableAt ℝ (x.proper g) p

lemma ae_good : ∀ᵐ p ∂volume, x.Good g p := by
  have cv : ConvexOn ℝ (K ×ˢ univ) (x.proper g) := by
    let l : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ) :=
      { toFun := fun p => (p.1, p.2 * B)
        map_add' := fun _ _ => Prod.ext rfl (add_mul ..)
        map_smul' := fun _ _ => Prod.ext rfl (mul_assoc ..) }
    have h := x.lines.restrict (show K ⊆ wing K from fun _ => o.valid.toWing)
    have pre : l ⁻¹' (K ×ˢ univ) = K ×ˢ univ := by ext; simp [l]
    rw [← pre]
    exact (h.convex_gap o.valid.convex g).comp_linearMap l
  exact (ae_diff (o.valid.isOpen.prod isOpen_univ) cv (volume.prod volume)).mono fun p hp h => hp ⟨h, trivial⟩

variable (f : Flight o)

def Tuned := ∀ n, x.Good g (f.sample n)

lemma exact_sample (n m) (u : ι → ℝ) (p : ℝ) :
    x.proper g (f.sample n + e.η (n,m) • (u,p/B)) = gap (x.raw f u p (n,m)) g := by

  rw [proper, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  dsimp only
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ x.pos.ne']
  rfl

private lemma error (h : x.Tuned g f) (u : ι → ℝ) (p : ℝ) :
    Tendsto (fun i =>
      ((gap (x.raw f u p i) g - gap (x.raw f 0 0 i) g) +
        (gap (x.raw f (-u) (-p) i) g - gap (x.raw f 0 0 i) g)) / e.η i)
      W.f (𝓝 0) := by
  refine Sky.iter ?_ tendsto_const_nhds
  intro n
  have he : Tendsto (fun m => ‖(e.η (n,m))⁻¹‖) S.f atTop := by
    have hl : Tendsto (fun m => e.η (n,m)) S.f (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨slim n, .of_forall fun _ => e.pos _⟩
    exact tendsto_norm_atTop_atTop.comp (tendsto_inv_nhdsGT_zero.comp hl)
  have sl (u p) : Tendsto
      (fun m => (gap (x.raw f u p (n,m)) g - gap (x.raw f 0 0 (n,m)) g) / e.η (n,m)) S.f
      (𝓝 (fderiv ℝ (x.proper g) (f.sample n) (u,p/B))) := by
    refine ((h n (f.mem n)).hasFDerivAt.lim _ he).congr (fun m => ?_)
    rw [inv_inv, exact_sample, raw_const, mul_zero, add_zero, div_eq_inv_mul]
    rfl
  have ht := (sl u p).add (sl (-u) (-p))

  rw [show (-u,-p/B) = -(u,p/B) by rw [neg_div]; rfl, map_neg, add_neg_cancel] at ht
  simpa only [add_div] using ht

def dust := (x.screen f).lo ⊔ x.see g

/-- Opposite planes separate modulo year cut plus layer base. -/
lemma separate (h : x.Tuned g f) (u : ι → ℝ) (p : ℝ) :
    ((x.spectrum f).plane u p ⊔ x.dust g f) ⊓
      ((x.spectrum f).plane (-u) (-p) ⊔ x.dust g f) ≤ x.dust g f := by
  rw [dust, x.lo]
  simp only [x.plane, see, lift, ← rise_sup, ← rise_inf]
  rw [rise_le_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (x.error g f h u p)
    (.of_forall fun i => div_nonneg (gap_nonneg ..) (e.pos i).le) ?_
  filter_upwards [(x.stand f).feasible u, (x.stand f).feasible (-u)] with i hp hm
  apply div_le_div_of_nonneg_right _ (e.pos _).le
  let cp := (x.lines.beam hp).fee (f.b B i + e.η i * p)
  let cm := (x.lines.beam hm).fee (f.b B i + e.η i * -p)
  rw [show x.raw f u p i = cp 0 by unfold cp; rw [Beam.fee_get, add_zero]; rfl,
      show x.raw f (-u) (-p) i = cm 0 by unfold cm; rw [Beam.fee_get, add_zero]; rfl,
      raw_const, mul_zero, add_zero]

  refine collision cp cm _ _ fun t => ?_
  have h₂ : (0:ℝ) ≤ 1/2 := by norm_num
  have chord := x.lines.chord hp hm (f.b B i + e.η i * p + t)
    (f.b B i + e.η i * -p + -t) h₂ h₂ (by norm_num)
  rw [show (1/2:ℝ) • (f.y i + e.η i • u) + (1/2:ℝ) • (f.y i + e.η i • -u) = f.y i by
        ext; simp; ring,
      show 1/2 * (f.b B i + e.η i * p + t) + 1/2 * (f.b B i + e.η i * -p + -t) =
        f.b B i by ring] at chord
  exact chord

lemma supports {s} (hs : MeasurableSet s) {u h}
    (hu : ∀ w, o.canvas w ∈ s → 1 ≤ h - u ⬝ᵥ w) :
    (x.screen f).mask s ⊔ x.image f g ≤ (x.spectrum f).plane u h ⊔ x.dust g f := by
  apply sup_le _ (le_trans (show x.image f g ≤ x.dust g f from inf_le_left) le_sup_right)
  rw [x.mask]
  apply le_trans _ (sup_le_sup le_rfl
    (show (x.spectrum f).plane 0 0 ≤ x.dust g f by rw [← lo]; exact le_sup_left))
  rw [(x.spectrum f).le_iff ((x.spectrum f).read_mask (o.preMeas hs))
    ((x.spectrum f).sup ((x.spectrum f).read_plane ..) ((x.spectrum f).read_const _))]
  refine .of_forall fun w => ?_
  rw [Pi.sup_apply]
  by_cases hw : w ∈ o.canvas ⁻¹' s
  · rw [indicator_of_mem hw]
    exact le_sup_of_le_left (hu w hw)
  · rw [indicator_of_notMem hw]
    exact le_sup_right

lemma frays (tune : x.Tuned g f) : Frays (x.screen f) (x.image f g) where
  lo := (x.layer f g).1
  hi := (x.layer f g).2
  ind := by
    intro i p q hp s t hs ht hl hr
    classical
    let k := 2 / (q-p)
    let u : ι → ℝ := Pi.single i (k * o.z i)
    have eq (w) : u ⬝ᵥ w = k * o.canvas w i := by
      rw [single_dotProduct, mul_assoc]; rfl
    have hk : 0 ≤ k := div_nonneg (by norm_num) (sub_nonneg.mpr hp.le)
    have hk' : k * (q-p) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
    refine le_inf (le_trans ?_ (x.separate g f tune u (1+k*p)))
      (inf_le_of_left_le (sup_le ((x.screen f).le_hi hs) (x.layer f g).2))
    refine inf_le_inf (x.supports g f hs ?_) (x.supports g f ht ?_)
    · intro w hw
      rw [eq]
      linarith [mul_le_mul_of_nonneg_left (hl _ hw) hk]
    · intro w hw
      rw [neg_dotProduct, eq]
      linarith [mul_le_mul_of_nonneg_left (hr _ hw) hk]

end Spot

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
