module

public import OAI.NumberTheory.RankCircuits.Leaf.Entropy
public import OAI.NumberTheory.RankCircuits.Ramp.Size

/-! Entropy of packet readings; OAI.NumberTheory.EllipticRank: replacing ray statistics in this file,
incorporating/adapting code from seed Listen and Lit and Lantern.Rays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack

variable {E : EC.Env} {B C P : Obj.{0}}

section

variable [f : HFinite P] [n : Nonempty P]

@[internal] def hH (X : P ⟶ᵢ B) : ℝˢ := ★(letI := f; letI := n; H X)

@[trop_trigger hH] theorem hH_bounds (X : P ⟶ᵢ B) :
    0 ≤ hH X ∧ hH X ≤ Ramp.info P := by
  standardize with f n
  refine ⟨H_nonneg _,le_trans (b:=H (@id P)) ?_ (H_le_log_card _)⟩
  exact Factors.H_le (fun _ _ => congrArg X)

theorem hH_le_info (X : P ⟶ᵢ B) [u : HFinite B] : hH X ≤ Ramp.info B := by
  standardize with f n u; exact H_le_log_card _

end

@[trop_trigger Ramp.info] theorem info_packet (E : EC.Env) :
    0 ≤ Ramp.info (Packet E) ∧ Ramp.info (Packet E) ≺ Q 891 :=
  ⟨Ramp.info_nonneg _, Ramp.info_packet_bound E⟩

@[internal] def joint (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) : P ⟶ᵢ (B ×ᵢ C) := ★(fun p => (X p,Y p))

@[internal] def nilRead (P : Obj.{0}) : P ⟶ᵢ fixed Unit := ★(fun _ => ())

variable {I : Obj.{0}}

@[internal] def hFactors (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) := ★(Factors X Y)
@[internal] def hSame (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) := ★(Same X Y)

section
variable [f : HFinite P] [n : Nonempty P]

@[internal] def hIndep (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) :=
  ★(letI := f; letI := n; Indep X Y)

@[internal] def hUniform [g : HFinite B] [q : Nonempty B] (X : P ⟶ᵢ B) :=
  ★(letI := f; letI := n; letI := g; letI := q; Uniform X)

@[internal] def hMutual (X : P ⟶ᵢ I ⟶ᵢ B) :=
  ★(letI := f; letI := n; Mutual (fun i p => X p i))

end

@[internal] def coord (X : P ⟶ᵢ I ⟶ᵢ B) (i : I) : P ⟶ᵢ B := ★(fun p => X p i)

/-- Restrict signal to a subset. -/
@[internal] def face (X : P ⟶ᵢ I ⟶ᵢ B) (s : IPred I) :
    P ⟶ᵢ ISub s ⟶ᵢ B := ★(fun p i => X p i.val)

@[refl] theorem hFactors.refl (X : P ⟶ᵢ B) : hFactors X X := by
  standardize; exact Factors.refl _

theorem hFactors_iff (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) :
    hFactors X Y ↔ ∀ x y, Y x = Y y → X x = X y := by standardize; rfl

theorem hFactors.trans {X : P ⟶ᵢ B} {Y : P ⟶ᵢ C} {Z : P ⟶ᵢ I}
    (h : hFactors X Y) (g : hFactors Y Z) : hFactors X Z := by
  standardize with h g; exact h.trans g

theorem hSame_iff (X : P ⟶ᵢ B) (Y : P ⟶ᵢ C) :
    hSame X Y ↔ hFactors X Y ∧ hFactors Y X := by standardize; rfl

@[refl] theorem hSame.refl (X : P ⟶ᵢ B) : hSame X X :=
  (hSame_iff ..).mpr ⟨.refl _,.refl _⟩

@[symm] theorem hSame.symm {X : P ⟶ᵢ B} {Y : P ⟶ᵢ C} (h : hSame X Y) : hSame Y X :=
  (hSame_iff ..).mpr ((hSame_iff ..).mp h).symm

section
variable [f : HFinite P] [n : Nonempty P]

@[symm] theorem hIndep.symm {X : P ⟶ᵢ B} {Y : P ⟶ᵢ C}
    (h : hIndep X Y) : hIndep Y X := by
  standardize with f n h; exact h.symm

theorem hIndep.of {D : Obj.{0}} {X : P ⟶ᵢ B} {Y : P ⟶ᵢ C} (h : hIndep X Y)
    {U : P ⟶ᵢ I} {W : P ⟶ᵢ D} (u : hFactors U X) (w : hFactors W Y) :
    hIndep U W := by standardize with f n h u w; exact h.of u w

theorem hIndep.of_uniform [g : HFinite B] [u : HFinite C] [r : Nonempty B] [s : Nonempty C]
    {X : P ⟶ᵢ B} {Y : P ⟶ᵢ C} (h : hUniform (joint X Y)) : hIndep X Y := by
  standardize with f n g u r s h; exact Indep.of_uniform h

theorem hUniform.H_eq [g : HFinite B] [r : Nonempty B] {X : P ⟶ᵢ B}
    (h : hUniform X) : hH X = Ramp.info B := by
  standardize with f n g r h; exact h.H_eq

theorem hUniform.mutual [g : HFinite B] [r : Nonempty B] [u : HFinite I]
    {X : P ⟶ᵢ I ⟶ᵢ B} (h : hUniform X) : hMutual X := by
  standardize with f n g r u h; exact Mutual.of_uniform h

theorem hUniform.coord [g : HFinite B] [r : Nonempty B] [u : HFinite I]
    {X : P ⟶ᵢ I ⟶ᵢ B} (h : hUniform X) (j : I) : hUniform (Leaf.coord X j) := by
  standardize with f n g r u h; exact h.comp (uniform_coordinate j)

end

@[internal] def hSeparate (X : Packet E ⟶ᵢ B) (Y : Packet E ⟶ᵢ C) :=
  ★(Function.Injective (fun p => (X p,Y p)))

end OAI.NumberTheory.RankCircuits.Leaf
