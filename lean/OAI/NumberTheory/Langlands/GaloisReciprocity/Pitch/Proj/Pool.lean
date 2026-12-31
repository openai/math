module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Product
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw

/-!
# Pooled lens comparison

Several lenses from the same pair of slots: combine to a single sight,
weighted by area. In particular a pooled pairing computes the lens
objective of a sampler; we can compare flag geometry in this common screen.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

variable {K : Sky} {S : Static} {F : Surface K S} {X Y : Shape K}

/-- Pooled lens sight data, used with `Pool.Valid`. -/
structure Pool (F : Surface K S) (X Y : Shape K) extends Sight (F.slot X) (F.slot Y) where
  ι : Type
  [fin : Fintype ι]
  shot : ι → Shot
  res (i) : Beam screen (F.lens (shot i) X Y).screen

attribute [instance] Pool.fin

namespace Pool

variable (p : Pool F X Y) {A : Alphabet}

instance : Nonempty (Pool F X Y) :=
  let d : Shot := ⟨⟨2,Nat.prime_two⟩, 1, .high⟩
  ⟨{ F.lens d X Y with ι := Unit, shot := fun _ => d, res := fun _ => .id _ }⟩

def total := ∑ i, (p.shot i).area X Y

def wt (i) := (p.shot i).area X Y / p.total

/-- Total area relative to product mass. -/
def factor := p.total / (X.mass * Y.mass)

/-- Average weight for cost transfer. -/
def mean (w : Nat.Primes → ℝ) := ∑ i, p.wt i * w (p.shot i).p

structure Valid : Prop where
  on (i) : (p.shot i).On X Y
  pos : 0 < p.total
  rank : p.screen.rank = 1
  split : Split p.screen (fun i => (F.lens (p.shot i) X Y).screen) p.res p.wt
  left (i) : (p.res i).comp p.left = F.left (p.shot i) X Y
  right (i) : (p.res i).comp p.right = F.right (p.shot i) X Y

namespace Valid

variable {p} (h : p.Valid)
include h

lemma factor_pos (hx : 0 < X.mass) (hy : 0 < Y.mass) : 0 < p.factor :=
  div_pos h.pos (mul_pos hx hy)

lemma sum_wt : ∑ i, p.wt i = 1 := by
  simp only [wt, ← Finset.sum_div]
  exact div_self h.pos.ne'

lemma total_mul_wt (i) : p.total * p.wt i = (p.shot i).area X Y :=
  mul_div_cancel₀ _ h.pos.ne'

lemma area_nonneg (i) : 0 ≤ (p.shot i).area X Y := by
  rw [← h.total_mul_wt]
  exact mul_nonneg h.pos.le (h.split.nonneg i)

lemma res_left (i) (x : (F.slot X).Flag A) :
    (p.res i).flag (p.left.flag x) = (F.left (p.shot i) X Y).flag x := by
  rw [← Beam.flag_comp, h.left]

lemma res_right (i) (x : (F.slot Y).Flag A) :
    (p.res i).flag (p.right.flag x) = (F.right (p.shot i) X Y).flag x := by
  rw [← Beam.flag_comp, h.right]

lemma rk_eq (x : p.screen.Cut A) :
    p.total * rk x = ∑ i, (p.shot i).area X Y * rk ((p.res i).cut x) := by
  rw [h.split.rk_eq, Finset.mul_sum]
  simp only [← mul_assoc, h.total_mul_wt]

lemma pair_eq (x y : p.screen.Flag A) :
    p.total * x.pair y =
      ∑ i, (p.shot i).area X Y * ((p.res i).flag x).pair ((p.res i).flag y) := by
  rw [h.split.pair_eq, Finset.mul_sum]
  simp only [← mul_assoc, h.total_mul_wt]

lemma dist_sq_eq (x y : p.screen.Flag A) :
    p.total * dist x y ^ 2 =
      ∑ i, (p.shot i).area X Y * dist ((p.res i).flag x) ((p.res i).flag y) ^ 2 := by
  rw [h.split.dist_sq_eq, Finset.mul_sum]
  simp only [← mul_assoc, h.total_mul_wt]

lemma d1_eq (x y : p.screen.Flag A) :
    p.total * x.d1 y =
      ∑ i, (p.shot i).area X Y * ((p.res i).flag x).d1 ((p.res i).flag y) := by
  rw [h.split.d1_eq, Finset.mul_sum]
  simp only [← mul_assoc, h.total_mul_wt]

end Valid

section Make

variable {ι : Type} [Fintype ι]

/-- Unbundled product with prescribed indexing, for construction. -/
structure Raw (F : Surface K S) (X Y : Shape K) (D : ι → Shot) where
  screen : Screen S
  res (i) : Beam screen (F.lens (D i) X Y).screen
  split : Split screen _ res (fun i => (D i).area X Y / (∑ j, (D j).area X Y))

def Raw.pool {D : ι → Shot} (a : Raw F X Y D) : Pool F X Y where
  screen := a.screen
  left := a.split.lift (fun i => F.left (D i) X Y)
  right := a.split.lift (fun i => F.right (D i) X Y)
  ι := ι
  shot := D
  res := a.res

theorem make (hf : F.LensLaw) (D : ι → Shot)
    (hd : ∀ i, (D i).On X Y) (ha : ∀ i, 0 ≤ (D i).area X Y)
    (hpos : 0 < ∑ i, (D i).area X Y) :
    ∃ a : Raw F X Y D, a.pool.Valid := by
  let L (i) := (F.lens (D i) X Y).screen
  let w (i) := (D i).area X Y / (∑ j, (D j).area X Y)
  have he : ∑ i, w i * (L i).rank = 1 := by
    have sum : ∑ i, w i = 1 := by simp [w, ← Finset.sum_div, hpos.ne']
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) sum
    rcases (ha i).eq_or_lt with h|h
    · simp [w, ← h]
    · rw [show (L i).rank = 1 from (hf.lens_rank (hd i)).mpr h, mul_one]
  obtain ⟨V, res, hs⟩ := Split.exists_product L w (fun i => div_nonneg (ha i) hpos.le)
    (fun i hi => div_pos ((hf.lens_rank (hd i)).mp hi) hpos) (.inr he)
  refine ⟨⟨V, res, hs⟩, ⟨hd, hpos, hs.rank_eq.trans he, hs, ?_, ?_⟩⟩
  · intro i; exact Beam.ext fun x => hs.cut_lift _ i x
  · intro i; exact Beam.ext fun x => hs.cut_lift _ i x

end Make
end Pool

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-!
## Stripping the left side of a lens

Linear formulas for pairing and discrepancy when partitioning the left slot.
Assume here the geometric conditions for the areas (for use later with grids).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

variable {K : Sky} {S : Static} {F : Surface K S} {X Y : Shape K}
  {ι : Type} [Fintype ι] {U : ι → Shape K} {d : Shot}

/-- Geometric hypotheses. -/
structure Strips (d : Shot) (X Y : Shape K) (U : ι → Shape K) : Prop where
  on : d.On X Y
  panes : d.Panes X Y U (fun _ => Y)
  nonneg (i) : 0 ≤ d.area (U i) Y

namespace Strips

variable (h : Strips d X Y U)
include h

lemma area_nonneg : 0 ≤ d.area X Y := by
  rw [h.panes.sum]
  exact Finset.sum_nonneg (fun i _ => h.nonneg i)

lemma mul_wt (i) : d.area X Y * (d.area (U i) Y / d.area X Y) = d.area (U i) Y := by
  by_cases h0 : d.area X Y = 0
  · rw [h0, zero_mul]
    rw [h.panes.sum] at h0
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.nonneg j)).mp h0 i
      (Finset.mem_univ i)).symm
  exact mul_div_cancel₀ _ h0

variable (hf : F.FocusLaw) (hs : F.SlotLaw) {A : Alphabet}

abbrev beam (i) := hf.focus h.on (h.panes.left i) (h.panes.right i)

include hf

lemma split :
    Split _ _ (h.beam hf) (fun i => d.area (U i) Y / d.area X Y) :=
  hf.focus_split _ h.panes

lemma flag_left (m : X.Partition U) (x : (F.slot X).Flag A) (i) :
    (h.beam hf i).flag ((F.left d X Y).flag x) =
      (F.left d (U i) Y).flag ((F.proj m i).flag x) := by
  rw [← Beam.flag_comp, ← Beam.flag_comp]
  exact congrArg (fun b => b.flag x) (hf.isFocus h.on (h.panes.left i) (h.panes.right i)).left

include hs

lemma right (i) :
    (h.beam hf i).comp (F.right d X Y) = F.right d (U i) Y := by
  have he := (hf.isFocus h.on (h.panes.left i) (h.panes.right i)).right
  refine he.trans ?_
  rw [Surface.res, hs.crop_refl]
  exact Beam.ext (fun _ => rfl)

lemma flag_right (y : (F.slot Y).Flag A) (i) :
    (h.beam hf i).flag ((F.right d X Y).flag y) =
      (F.right d (U i) Y).flag y := by
  rw [← Beam.flag_comp, h.right hf hs]

lemma rk_right (y : (F.slot Y).Cut A) :
    d.area X Y * rk ((F.right d X Y).cut y) =
      ∑ i, d.area (U i) Y * rk ((F.right d (U i) Y).cut y) := by
  rw [(h.split hf).rk_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, h.mul_wt, ← Beam.cut_comp, h.right hf hs]

lemma pair (m : X.Partition U) (x : (F.slot X).Flag A) (y : (F.slot Y).Flag A) :
    d.area X Y * ((F.left d X Y).flag x).pair ((F.right d X Y).flag y) =
      ∑ i, d.area (U i) Y *
        ((F.left d (U i) Y).flag ((F.proj m i).flag x)).pair ((F.right d (U i) Y).flag y) := by
  rw [(h.split hf).pair_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, h.mul_wt, h.flag_left hf m, h.flag_right hf hs]

lemma dist_sq (m : X.Partition U) (x : (F.slot X).Flag A) (y : (F.slot Y).Flag A) :
    d.area X Y * dist ((F.left d X Y).flag x) ((F.right d X Y).flag y) ^ 2 =
      ∑ i, d.area (U i) Y *
        dist ((F.left d (U i) Y).flag ((F.proj m i).flag x)) ((F.right d (U i) Y).flag y) ^ 2 := by
  rw [(h.split hf).dist_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, h.mul_wt, h.flag_left hf m, h.flag_right hf hs]

end Strips
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
