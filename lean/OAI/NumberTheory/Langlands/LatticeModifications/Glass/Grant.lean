module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fine.FineArt

/-!
# Earning by items
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

/-- Earn cost for `x` by costs on the region. Pointwise. β is physical fee scale. -/
def Grant {X : C} (h β : ℝ) (items : Set (Sb X)) (cent buck : ℝ)
    (x : Sb X) (δ ε : ℝ) :=
  ∀ f : Fine X h, (∀ a ∈ items, f.loss a ≤ δ * f.tax * (β * cent)) →
    f.loss x ≤ ε * f.tax * (β * buck)

namespace Grant

variable {X : C} {h β c b ε ε' δ : ℝ} {items : Set (Sb X)}
  {x y : Sb X}

lemma gap (g : Grant h β items c b x δ ε) {z : Sb X}
    (hy : ∀ a ∈ items, gap a z ≤ δ * (β * c)) :
    Langlands.gap x z ≤ ε * (β * b) := by
  simpa [Fine.sink] using g (Fine.sink _ z)
    (by simpa [Fine.sink] using hy)

lemma close (hx : Killed h x.obj) (hy : Killed h y.obj)
    (err : Langlands.gap x y ≤ (ε' - ε) * (β * b))
    (g : Grant h β items c b y δ ε) :
    Grant h β items c b x δ ε' := by
  intro f hf
  refine (f.gap hx hy).trans ((add_le_add (g f hf)
    (mul_le_mul_of_nonneg_left err f.nonneg)).trans ?_)
  exact le_of_eq (by ring)

lemma array {κ : ℝ} (hd : 0 ≤ δ) (hf : δ * κ ≤ ε/2)
    (hp : 0 ≤ β) (hb : 0 ≤ b)
    (hx : Killed h x.obj) {ι : Type*} (a : ι → Sb X) (s : Finset ι)
    (ha : ∀ i ∈ s, Killed h (a i).obj)
    (card : s.card * c ≤ κ * b)
    (err : Langlands.gap x (s.sup a) ≤ (ε/2) * (β*b))
    (item : ∀ f : Fine X h,
      (∀ t ∈ items, f.loss t ≤ δ * f.tax * (β*c)) →
        ∀ i ∈ s, f.loss (a i) ≤ δ * f.tax * (β*c)) :
    Grant h β items c b x δ ε := by
  apply close (ε := ε/2) hx (Fine.stopped _ _ ha) (by rwa [show ε-ε/2 = ε/2 by ring])
  intro f h
  refine (f.budget _ _ ha (item f h)).trans ?_
  have := f.nonneg
  calc
    _ = δ * f.tax * β * (s.card * c) := by ring
    _ ≤ δ * f.tax * β * (κ * b) := by gcongr
    _ = δ * κ * f.tax * (β * b) := by ring
    _ ≤ _ := by gcongr

end Grant

variable [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]
  {A B D : FB C}
  (e : IsoA (A ⊗ₒ B) D)
  {h W β c d b w p q δ ε δ' : ℝ}

/-- Pay the left from region `r`, right separately for each left item. -/
lemma Grant.cross
    (hw : 0 ≤ W) (hb : 0 ≤ β) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hy : 0 ≤ w)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hg : 0 ≤ δ) (hl : 0 ≤ δ')
    {r : Set (Sb (win W A))}
    {s : Set (Sb (win W D))}
    {x : Sb (win W A)} {y : Sb (win W B)}
    (rate : AtRate h (q*w) y)
    (cheap : ∀ a ∈ r, AtRate h (p*c) a)
    (left : Grant h β r c b x δ' (ε/q))
    (right : ∀ a ∈ r, ∃ t, Grant h β t d w y δ (δ'/p) ∧
      ∀ u ∈ t, enamel e h a u ∈ s) :
    Grant h β s (c*d) (b*w) (enamel e h x y) δ ε := by
  intro f hf
  have pp : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have qq : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine (left (f.left e hw rate) ?_).trans ?_
  swap
  · change ε/q * (f.tax * (q*w)) * _ ≤ _
    exact le_of_eq (by field_simp)
  · intro a ha
    obtain ⟨t, pa, ht⟩ := right a ha
    have := f.nonneg
    refine (pa (f.right e hw (cheap a ha)) ?_).trans ?_
    swap
    · change δ'/p * (f.tax * (p*c)) * (β*w) ≤ δ' * (f.tax * (q*w)) * (β*c)
      calc
        _ = δ' * (f.tax * (1*w)) * (β*c) := by field_simp
        _ ≤ _ := by gcongr
    · intro u hu
      refine (hf _ (ht u hu)).trans ?_
      show _ ≤ δ * (f.tax * (p*c)) * (β*d)
      calc
        _ = δ * (f.tax * (1*c)) * (β*d) := by ring
        _ ≤ _ := by gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
