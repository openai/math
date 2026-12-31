module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Rows
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Componentwise subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Rows

variable {ι : Type} [Fintype ι] {C : Ac.{0}} [Abel C]
  {X Y : ι → C} {S T : C}
variable (s : Rows X S) (t : Rows Y T)

def bundle (L : ∀ i, Sb (X i)) : Sb S :=
  Finset.univ.sup fun i => (s.incl i).push (L i)

lemma bundle_le {L} {M} :
    s.bundle L ≤ M ↔ ∀ i, (s.incl i).push (L i) ≤ M := by
  simp [bundle]

lemma incl_le (L) (i) : (s.incl i).push (L i) ≤ s.bundle L :=
  s.bundle_le.mp le_rfl i

lemma proj_bundle (L) (i) : (s.proj i).push (s.bundle L) = L i := by
  refine le_antisymm (Mor.push_le_iff.mpr (s.bundle_le.mpr fun j => ?_)) ?_
  · rw [← Mor.push_le_iff, ← Mor.seq_push]
    by_cases e : j = i
    · subst j
      rw [s.diag, Mor.aid_push]
    rw [s.off e, Mor.zero_push]
    exact bot_le
  have h := (s.proj i).push_mono (s.incl_le L i)
  rwa [← Mor.seq_push, s.diag, Mor.aid_push] at h

lemma rows_le {A B : Sb S}
    (h : ∀ i, (s.incl i).push ((s.proj i).push A) ≤ B) : A ≤ B := by
  rw [← Sb.range_incl A, ← Sb.ker_proj B, Mor.range_le_ker_iff,
    ← Mor.seq_aid A.incl, ← s.total, Mor.seq_sum, Mor.sum_seq]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Mor.range_le_ker_iff]
  simpa [Mor.range_seq, Mor.seq_push] using h i

lemma le_bundle {A} {L} :
    A ≤ s.bundle L ↔ ∀ i, (s.proj i).push A ≤ L i :=
  ⟨fun h i => ((s.proj i).push_mono h).trans_eq (s.proj_bundle L i),
    fun h => s.rows_le fun i => ((s.incl i).push_mono (h i)).trans (s.incl_le L i)⟩

lemma bundle_le_bundle {K L} : s.bundle K ≤ s.bundle L ↔ ∀ i, K i ≤ L i := by
  rw [s.le_bundle]
  simp_rw [s.proj_bundle]

lemma bundle_bot : s.bundle (fun _ => ⊥) = ⊥ := by
  rw [← le_bot_iff, s.bundle_le]
  simp

lemma bundle_top : s.bundle (fun _ => ⊤) = ⊤ := by
  rw [← top_le_iff, s.le_bundle]
  simp

lemma bundle_sup (K L) : s.bundle (fun i => K i ⊔ L i) = s.bundle K ⊔ s.bundle L := by
  apply le_antisymm
  · rw [s.bundle_le]
    intro i
    rw [Mor.push_sup]
    exact sup_le_sup (s.incl_le _ i) (s.incl_le _ i)
  simp [s.bundle_le_bundle]

lemma bundle_inf (K L) : s.bundle (fun i => K i ⊓ L i) = s.bundle K ⊓ s.bundle L := by
  apply le_antisymm
  · simp [s.bundle_le_bundle]
  rw [s.le_bundle]
  exact fun i => le_inf (s.le_bundle.mp inf_le_left i) (s.le_bundle.mp inf_le_right i)

lemma bundle_map {D : Ac.{0}} [Abel D] (F : AF C D) (hF : F.RightExact) (L) :
    (s.map F).bundle (fun i => F.sub (L i)) = F.sub (s.bundle L) := by
  apply le_antisymm
  · exact (s.map F).bundle_le.mpr fun i =>
      le_trans (hF.sub_push ..).ge (F.sub_mono (s.incl_le _ i))
  rw [(s.map F).le_bundle]
  intro i
  exact le_trans (hF.sub_push (s.proj i) _).ge (F.sub_mono (s.proj_bundle L i).le)

lemma bundle_reindex (e : ∀ i, IsoA (Y i) (X i)) (L) :
    (s.reindex e).bundle L = s.bundle (fun i => (e i).hom.push (L i)) := by
  simp only [bundle, reindex, Mor.seq_push]

namespace Has

variable {s t} {f : ∀ i, Mor (X i) (Y i)} {g : Mor S T} (h : s.Has t f g)
include h

lemma push (K) : g.push (s.bundle K) = t.bundle (fun i => (f i).push (K i)) := by
  apply le_antisymm
  · rw [t.le_bundle]
    intro i
    rw [← Mor.seq_push, h.proj, Mor.seq_push, s.proj_bundle]
  rw [t.bundle_le]
  intro i
  rw [← Mor.seq_push, ← h i, Mor.seq_push]
  exact g.push_mono (s.incl_le K i)

lemma pull (K) : g.pull (t.bundle K) = s.bundle (fun i => (f i).pull (K i)) := by
  apply le_antisymm
  · rw [s.le_bundle]
    intro i
    rw [← Mor.push_le_iff, ← Mor.seq_push, ← h.proj, Mor.seq_push]
    exact t.le_bundle.mp (Mor.push_le_iff.mpr le_rfl) i
  rw [← Mor.push_le_iff, h.push, t.bundle_le_bundle]
  exact fun i => Mor.push_le_iff.mpr le_rfl

lemma ker : g.ker = s.bundle (fun i => (f i).ker) := by
  simpa [t.bundle_bot] using h.pull (fun _ => ⊥)

lemma range : g.range = t.bundle (fun i => (f i).range) := by
  simpa [s.bundle_top] using h.push (fun _ => ⊤)

lemma epic (hf : ∀ i, (f i).Epic) : g.Epic := by
  rw [Mor.epic_iff_range, h.range]
  simp_rw [fun i => (hf i).range, t.bundle_top]

lemma isIso (hf : ∀ i, (f i).IsIso) : g.IsIso := by
  rw [Mor.isIso_iff]
  refine ⟨?_, h.epic fun i => (hf i).epic⟩
  rw [Mor.monic_iff_ker, h.ker]
  simp_rw [fun i => (hf i).monic.ker, s.bundle_bot]

end Has

end Rows

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
