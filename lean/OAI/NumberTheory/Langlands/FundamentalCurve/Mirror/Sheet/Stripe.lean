module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Passive stripes

The sector functor of a sheet first amplifies, then left-tensors by the
matched object. Its value at the passive sector object maps into the
sheet by `exit`, with range the sector cut. Via the split roster we
check joint monicity and obtain a biproduct isomorphism. A striped cut
is the union of the images of chosen passive subobjects.

Related files:
* `StripeProduct`: tensor and amplification
* `StripeCol`: columns
* `StripeValue`: rank and degree formulas under Stage laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

namespace Sheet

open CategoryTheory.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}

variable (s : Sheet S X)

abbrev warp (i : s.ι) : Sb (s.w.eval S.slot) := S.matched (s.r.mat i)

/-- The matched and amplified passive port of a sector in the sheet. -/
abbrev stripe (i : s.ι) : AF N C := S.amp.toAF.seq (tLeft (s.warp i).obj)

def hem (i : s.ι) : Mor (s.stripe i (s.r.p i)) (S.room s.w s.E) :=
  (s.warp i).incl ⊗ₐ S.amp.map (s.r.enter i)

variable [TensorExact C]

theorem range_hem (i : s.ι) : (s.hem i).range = S.sector s.r i := by
  rw [hem, Mor.range_tensor, Sb.range_incl]
  rfl

variable {s}
namespace Valid

theorem exists_exit (hs : s.Valid) (i : s.ι) :
    ∃ f, f ≫ₐ s.inc = s.hem i := hs.monic.exists_lift _ (by
  rw [hs.range, range_hem, Stage.carrier]
  exact Finset.le_sup (Finset.mem_univ i))

def exit (hs : s.Valid) (i : s.ι) : Mor (s.stripe i (s.r.p i)) X :=
  (hs.exists_exit i).choose

theorem exit_inc (hs : s.Valid) (i : s.ι) : hs.exit i ≫ₐ s.inc = s.hem i :=
  (hs.exists_exit i).choose_spec

theorem range_exit (hs : s.Valid) (i : s.ι) : (hs.exit i).range = s.sector i := by
  apply hs.monic.push_injective
  rw [← Mor.range_seq, exit_inc, range_hem, hs.push_sector]

omit [TensorExact C] in
/-- A passive idempotent whose move isolates the given exit; we need only
its two equations on exits. -/
theorem isolate (hs : s.Valid) (i : s.ι) :
    ∃ f : Mor s.E s.E,
      s.hem i ≫ₐ S.move s.w f = s.hem i ∧
      ∀ j, j ≠ i → s.hem j ≫ₐ S.move s.w f = 0 := by
  obtain ⟨π,on,off⟩ := hs.split
  refine ⟨π i ≫ₐ s.r.enter i, ?_, ?_⟩
  · rw [hem, Stage.move, tMap_seq_tMap, ← AF.map_seq, ← Mor.seq_assoc, on,
      Mor.seq_aid, Mor.aid_seq]
  intro j h
  rw [hem, Stage.move, tMap_seq_tMap, ← AF.map_seq, ← Mor.seq_assoc, off h,
    Mor.zero_seq, AF.map_zero]
  simp

theorem hem_monic (hs : s.Valid) (i : s.ι) : (s.hem i).Monic := by
  obtain ⟨π,on,_⟩ := hs.split
  apply (Sb.incl_monic _).tensor
  apply Mor.Monic.of_seq (g := S.amp.map (π i))
  rw [← AF.map_seq, on, AF.map_aid]
  exact (IsoA.refl _).hom_monic

theorem exit_monic (hs : s.Valid) (i : s.ι) : (hs.exit i).Monic := by
  apply Mor.Monic.of_seq (g := s.inc)
  rw [exit_inc]
  exact hs.hem_monic _

theorem bipro_iso (hs : s.Valid) : (bipro.desc hs.exit).IsIso := by
  refine Mor.isIso_iff.mpr ⟨?_, ?_⟩
  · intro x y h
    apply bipro.el_ext
    intro i
    obtain ⟨f,on,off⟩ := hs.isolate i
    have eq : bipro.desc hs.exit ≫ₐ s.inc ≫ₐ S.move s.w f =
        bipro.proj _ i ≫ₐ s.hem i := by
      apply bipro.ext_out
      intro j
      rw [bipro.incl_desc_seq, ← Mor.seq_assoc, exit_inc]
      by_cases h : j = i
      · subst j; rw [on,bipro.incl_proj_seq]
      · rw [off _ h, bipro.incl_proj_ne_seq _ h]
    apply hs.hem_monic
    rw [← Mor.seq_apply, ← Mor.seq_apply, ← eq, Mor.seq_apply, h, ← Mor.seq_apply]
  rw [Mor.epic_iff_range, ← top_le_iff, ← hs.top]
  apply Finset.sup_le
  intro i _
  rw [← hs.range_exit, ← bipro.incl_desc hs.exit i, Mor.range_seq]
  exact Mor.push_le_range _ _

variable [Abel N]

def band (hs : s.Valid) (i : s.ι) (U : Sb (s.r.p i)) : Sb X :=
  (hs.exit i).push ((s.stripe i).sub U)

def striped (hs : s.Valid) (u : ∀ i, Sb (s.r.p i)) : Sb X :=
  Finset.univ.sup fun i => hs.band i (u i)

theorem band_top (hs : s.Valid) (i : s.ι) :
    hs.band i ⊤ = s.sector i := by
  rw [band, AF.sub_top, Mor.push_top, hs.range_exit]

theorem striped_top (hs : s.Valid) : hs.striped (fun _ => ⊤) = ⊤ := by
  simp only [striped, hs.band_top, hs.top]

end Valid

/-- Compare a family of exits with a spanning family of maps. -/
theorem covered {A : s.ι → C} (f : ∀ i, Mor (A i) X)
    (e : ∀ i, IsoA (A i) (s.stripe i (s.r.p i)))
    (sq : ∀ i, f i ≫ₐ s.inc = (e i).hom ≫ₐ s.hem i)
    (cov : Finset.univ.sup (fun i => (f i).range) = ⊤) :
    s.inc.range = S.carrier s.r := by
  have eq (i) : s.inc.push (f i).range = S.sector s.r i := by
    rw [← Mor.range_seq, sq, Mor.range_seq, (e i).hom_epic.range, Mor.push_top, range_hem]
  unfold Stage.carrier
  apply le_antisymm
  · rw [← Mor.push_top, ← cov, Mor.push_le_iff, Finset.sup_le_iff]
    intro i hi
    rw [← Mor.push_le_iff, eq]
    exact Finset.le_sup hi
  apply Finset.sup_le
  intro i _
  rw [← eq]
  exact Mor.push_le_range ..

theorem Valid.sup_range (hs : s.Valid) : Finset.univ.sup (fun i => (hs.exit i).range) = ⊤ := by
  simp only [hs.range_exit, hs.top]
