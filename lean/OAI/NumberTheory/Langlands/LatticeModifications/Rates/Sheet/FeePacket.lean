module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.FeeRow
import OAI.NumberTheory.Langlands.Digit.DirectPi

/-!
# Sector reading at a mixed packet

Each brush acts simultaneously on

* frame columns (`rows`),
* packet digits (the additive automorphism from `Wet`),
* common coordinates (`Wet.frame_lift`).

In particular needed partners remain compatible after composing brushes;
we do not need a `Wet` witness for the composite. Apply the glass lemma:
both views give the same fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet

open ArithmeticGeometry.Langlands

open Matrix Digit Period Real

variable {ρ : Type} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]


open AddMonoidHom (single)
open Pi (evalAddMonoidHom)

local notation "A" => AinfC p
local notation "C" => (ι → A)

variable (v : ρ → Sheet p ι)

abbrev bundleRel := ∀ i, (v i).Rel
abbrev bundleG := physical p (bundleRel v)

variable [DecidableEq ρ]

abbrev packPath (d : ℝ) : DShell p (bundleRel v) :=
  directPi fun i => (v i).digitPath d

def tinted (f : bundleRel v ≃+ bundleRel v) (d : ℝ) : DShell p (bundleRel v) :=
  project f.toAddMonoidHom (packPath v d)

def probeHeat (z : ρ → ℝ) : DShell p (bundleRel v) :=
  directPi fun i => delta (z i) (physical p _).std

abbrev digitSingle (i : ρ) :
    Loc p (DA p (v i).Rel) →ₗ[A] Loc p (DA p (bundleRel v)) :=
  DA.loc p (single (fun j => (v j).Rel) i)

variable [Fintype ρ]

abbrev digitJoint := FeeGlass.intoPacket (fun i => (v i).digitCol) (digitSingle v)

/-- Paired brushes on frame columns and packet digits. -/
def Glazed (B : Matrix ρ ρ ℚ) (f : bundleRel v ≃+ bundleRel v) : Prop :=
  ∃ e : (ρ → C) ≃ₗ[A] (ρ → C),
    (∀ x, frameJoint v (e x) = rows A B (frameJoint v x)) ∧
    ∀ x, digitJoint v (e x) = DA.loc p f.toAddMonoidHom (digitJoint v x)

variable {v} {l : ρ → ℕ} {B B' : Matrix ρ ρ ℚ} {f f' : bundleRel v ≃+ bundleRel v}

lemma Glazed.seq (h : Glazed v B f) (h' : Glazed v B' f') :
    Glazed v (B' * B) (f.trans f') := by
  obtain ⟨e,hf,hd⟩ := h
  obtain ⟨e',hf',hd'⟩ := h'
  refine ⟨e.trans e', fun x => ?_, fun x => ?_⟩
  · rw [LinearEquiv.trans_apply, hf', hf, rows_mul]
    rfl
  · rw [LinearEquiv.trans_apply, hd', hd, ← LinearMap.comp_apply, ← DA.loc_comp]
    rfl

private lemma pivot (h : Wet v l B) (i j) :
    ((evalAddMonoidHom (fun i => (v i).Rel) i).comp h.digit.toAddMonoidHom).comp
        (single (fun i => (v i).Rel) j) =
      (h.feeds i j).digit := by
  refine AddMonoidHom.ext fun y => ?_
  change h.digit (Pi.single j y) i = _
  rw [h.digit_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Pi.single_eq_same]
  intro k _ hne
  rw [Pi.single_eq_of_ne hne, map_zero]

lemma Wet.glazed (h : Wet v l B) : Glazed v B h.digit := by
  obtain ⟨e,hf,hd⟩ := h.frame_lift
  refine ⟨e,hf, fun x => ?_⟩
  rw [digitJoint, FeeGlass.intoPacket_apply]
  refine Eq.trans ?_ (DA.loc_sum_single (D := fun i => (v i).Rel) _)
  refine Finset.sum_congr rfl fun i _ => congrArg (digitSingle v i) ?_
  rw [hd, FeeGlass.intoPacket_apply, ← LinearMap.comp_apply, ← DA.loc_comp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pivot h i j]
  exact DFunLike.congr_fun
    (DA.loc_comp (D := (v j).Rel) (E := bundleRel v) (F := (v i).Rel) p _ _) _

private lemma independent_single (x : ∀ i, DLoc p (v i).Rel)
    (h : ∑ i, digitSingle v i (x i) = 0) (i : ρ) : x i = 0 := by
  have hr := congrArg (DA.loc p (evalAddMonoidHom (fun i => (v i).Rel) i)) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hr
  · exact (DA.loc_eval_single (D := fun i => (v i).Rel) i (x i)).symm.trans hr
  intro j _ hne
  exact DA.loc_eval_single_of_ne hne.symm _

private lemma floor_shift {M : Type} [AddCommGroup M] [Module A M]
    {d : ℝ} (hd : 0 ≤ d) (U : Raw p M) :
    floorLat d U = shift d U := by
  unfold floorLat shift
  refine iSup_congr fun q => iSup_congr fun h => ?_
  have hq := nonneg_of_mul_nonneg_left (hd.trans h) (logP_pos _)
  have hn : 0 ≤ q := by exact_mod_cast hq
  unfold sink qshift
  refine congrArg (fun f => U.map f) (LinearMap.ext fun x => ?_)
  rw [qmul_of_nonneg hn]
  rfl

variable {D T s : ℝ} {z : ρ → ℝ}

lemma Glazed.sector [Fr.ShapeAPI p]
    (hv : ∀ i, ∃ T₀, (v i).Valid s D T₀)
    (h : Glazed v B f)
    (hz : ∀ i, z i ∈ Set.Icc 0 T) (hD : T < D)
    {u : ℝ} (hu : u ∈ slit p) :
    part v B z u =
      exp u * boxGap p ((bundleG v).std u) ((tinted v f D ⊔ probeHeat v z) u)
      - ∑ i, z i * (v i).index u := by
  choose T₀ hv using hv
  obtain ⟨e,hf,hd⟩ := h
  obtain ⟨q,hq,hzq⟩ := plate_depth p hD (fun i => (hz i).2) u
  have E := FeeGlass.compare_packet _ _ (digitSingle v)
    hzq (fun i => (hv i).reads hu hq) independent_single
    (DA.loc_injective _ f.injective) hf hd
  rw [part, E]
  let std₁ := fun i => Digit.std p (DA p (v i).Rel)
  have top : FeeGlass.includeRows (digitSingle v) std₁ = (bundleG v).std u :=
    dPi_std (D := fun i => (v i).Rel)
  have path : FeeGlass.includeRows (digitSingle v) (fun i => (v i).digitPath D u)
      = packPath v D u :=
    (directPi_apply (fun i => (v i).digitPath D) u).symm
  have temp : FeeGlass.includeRows (digitSingle v)
      (fun i => floorLat (z i / exp u) (std₁ i)) = probeHeat v z u := by
    rw [probeHeat, directPi_apply]
    refine congrArg (FeeGlass.includeRows (digitSingle v)) (funext fun i => ?_)
    rw [floor_shift (div_nonneg (hz i).1 (exp_pos _).le), div_eq_mul_inv, ← exp_neg]
    rfl
  rw [top, path, temp]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet
