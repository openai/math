module

public import OAI.NumberTheory.Langlands.Mix
public import OAI.CategoryTheory.Langlands.ReductionTensor
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Score-shift passports

Record a decomposition of a bundle into the independent Gaussian wire
(large enough to absorb bounded shifts in score) and the rest.
Prices cut up the bundle in a special way: the price-dependent cut
is obtained using the anchor-wire Gaussian, with complementary cuts
of the right ranks.

Representatives:
* the whole Gaussian scanner score, with complementary cut coming
  from the non-anchor component score;
* appending anything (as spectator) to such a cut;
* moving around by isomorphisms;
* zero.

Used at scalar evaluations.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

universe u

variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {m : Micro} {X Y : FB C}

structure Examiner (m : Micro) (X : FB C) where
  A : FB C
  B : FB C
  iso : IsoA X (A ⊗ₒ B)
  a : NNReal
  b : NNReal
  anchor : Score (Sb (gen C A))
  law : anchor.law = gaussianReal 0 a
  large : m.peak ≤ (a : ℝ)
  split : (a : ℝ) + (b : ℝ) = m.peak ^ 2

namespace Examiner

variable (e : Examiner m X)

structure Card (F : ℝ → Sb (gen C X)) where
  rem : ℝ → Sb (gen C e.B)
  anti : Antitone rem
  incl (s y : ℝ) : (e.anchor.ge y).tensor (rem (s-y)) ≤
    ((gen C).map e.iso.hom).push (F s)
  wt : ℝ
  nonneg : 0 ≤ wt
  full (s : ℝ) : rk (F s) = wt * m.leafTail s
  part (s : ℝ) : rk (rem s) = wt * (gaussianReal 0 e.b).real (Set.Ici (m.peak ^ 2 + s))

def Stamp (F : ℝ → Sb (gen C X)) : Prop := Nonempty (e.Card F)

theorem bot : e.Stamp (fun _ => ⊥) :=
  ⟨{
    rem := fun _ => ⊥
    anti := antitone_const
    incl := by simp
    wt := 0
    nonneg := le_rfl
    full := by simp
    part := by simp }⟩

def push (i : IsoA X Y) : Examiner m Y :=
  { e with iso := i.symm.trans e.iso }

variable {e} {F : ℝ → Sb (gen C X)}

theorem Stamp.push (hf : e.Stamp F) (i : IsoA X Y) :
    (e.push i).Stamp (fun s => ((gen C).map i.hom).push (F s)) := by
  obtain ⟨b⟩ := hf
  refine ⟨⟨b.rem, b.anti, ?_, b.wt, b.nonneg, ?_, b.part⟩⟩
  · intro s y
    change _ ≤ ((gen C).map (i.inv ≫ₐ e.iso.hom)).push _
    rw [← Mor.seq_push, ← AF.map_seq, ← Mor.seq_assoc, i.hom_inv, Mor.aid_seq]
    exact b.incl ..
  · intro s
    rw [← b.full]
    exact (len _).sb_push_monic ((gen C).map_isIso i.hom_isIso).monic _

def tensor (e : Examiner m X) (Y : FB C) : Examiner m (X ⊗ₒ Y) :=
  { e with
    B := e.B ⊗ₒ Y
    iso := (e.iso.tensor (.refl _)).trans (tAssoc ..) }

variable [TensorMeasured (FG C)]

private theorem product {U V : FG C} (S : Sb U) (T : Sb V) :
    rk (S.tensor T) = rk S * rk T := by
  change (len (FG C)).rk (S.incl ⊗ₐ T.incl) = _
  rw [(len _).rk_monic (S.incl_monic.tensor T.incl_monic)]
  exact len_tObj ..

theorem Stamp.tensor (hf : e.Stamp F) (T : Sb (gen C Y)) :
    (e.tensor Y).Stamp (fun s => (F s).tensor (Y := gen C Y) T) := by
  obtain ⟨b⟩ := hf
  refine ⟨⟨fun s => (b.rem s).tensor (Y := gen C Y) T,
    fun _ _ h => Sb.tensor_mono (b.anti h) le_rfl, ?_,
    rk T * b.wt, mul_nonneg ((len _).sb_nonneg _) b.nonneg, ?_, ?_⟩⟩
  · intro s y
    change (e.anchor.ge y).tensor ((b.rem _).tensor T) ≤
      ((gen C).map (e.iso.hom ▷ₐ Y ≫ₐ (tAssoc _ _ _).hom)).push _
    rw [← Sb.assoc_push_tensor, AF.map_seq, gen_tensor, AF.map_aid,
      Mor.seq_push, Sb.push_tensor, Mor.aid_push]
    exact Mor.push_mono _ (Sb.tensor_mono (b.incl s y) le_rfl)
  · intro s
    rw [product, b.full, mul_comm _ (rk T), ← mul_assoc]
  · intro s
    change rk ((b.rem s).tensor T) = _ * (gaussianReal 0 e.b).real _
    rw [product, b.part, mul_comm _ (rk T), ← mul_assoc]

end Examiner
end OAI.NumberTheory.Langlands.LatticeModifications
