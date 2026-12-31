module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Tame
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Exponent
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.RSGeneric
public import OAI.NumberTheory.Langlands.AutoFamily.FamilyBasic
public import OAI.NumberTheory.Langlands.SphericalClassification
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.BZ.Unlinked
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Generic constituents have tame support

Assume Ramanujan through the given rank. Take a simultaneous spherical
place; the exterior support of this constituent is a multiset of rank-one
letters. Genericity, unitarity and the local exponent bound give the
strict shift bounds, then no relinking at any finite place.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open _root_.NumberField Filter BZ

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {σ : HilbDual (MGL n (Adele F))}

variable [AllClassification]

private lemma assemble (S : CuspSupport σ)
    (ht : ∀ i, (S.D.τ i).loc.Tempered)
    (hb : ∀ i, |S.D.b i| < 1 / 2)
    (hg : ∀ v : FinPlace F, (σ.loc v).toIrr.Generic) : Tame S := by
  let m (v : FinPlace F) (i) := (((S.D.τ i).loc v).toIrr.nu (S.D.b i)).blocks
  have hu (v) : ∀ s ∈ ∑ i, m v i, |s.exp| < 1 / 2 := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hs
    dsimp only [m] at hi
    rw [Irr.blocks_nu_real] at hi
    obtain ⟨t, h, rfl⟩ := Multiset.mem_map.mp hi
    have ht' := ((S.D.τ i).loc v).tempered_nonarch.mp (ht i v)
    rw [Seg.exp_shift, ht' t h, zero_add]
    exact hb i
  have e (v : FinPlace F) : (σ.loc v).toIrr.blocks = ∑ i, m v i := by
    apply (hg v).blocks_eq (PairwiseUnlinked.of_abs_lt (hu v))
    rw [S.finite v]
    let f : Multiset (Seg v.Comp) →+ Multiset (Letter v.Comp) :=
      ⟨⟨expand, expand_zero⟩, expand_add⟩
    change _ = f _
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Irr.expand_blocks _).symm
  exact ⟨ht, hb, e, fun v ↦ by rw [e v]; exact hu v⟩

variable [AllRankTwo] [HasNonarchAdmissibility] [Satake.Classify]

private lemma witness (S : CuspSupport σ)
    (v : FinPlace F) (hs : SplitsUnitary v.Comp) (hp : (σ.loc v).Spherical)
    (hg : (σ.loc v).toIrr.Generic)
    (i : S.D.ι) (ht : ((S.D.τ i).loc v).Tempered) (hq : ((S.D.τ i).loc v).Spherical) :
    |S.D.b i| < 1 / 2 := by
  have dp := ((σ.loc v).spherical_toIrr.mpr hp).data
  let y := ((S.D.τ i).loc v).toIrr
  have dq : Satake.Data y := (((S.D.τ i).loc v).spherical_toIrr.mpr hq).data
  have hr : 0 < y.rank := by rw [HilbDual.rank_toIrr]; exact S.D.pos _
  have hn : y.support ≠ 0 := by
    intro e
    simp [← y.sum_support_rank, e] at hr
  obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hn
  have h0 : l.exp = 0 := by
    have hy : y.Tempered := ((S.D.τ i).loc v).tempered_nonarch.mp ht
    exact hy l.toSeg (dq.blocks.symm ▸ Multiset.mem_map_of_mem _ hl)
  have hm : (l.shift (S.D.b i)).toSeg ∈ (σ.loc v).toIrr.blocks := by
    rw [dp.blocks]
    apply Multiset.mem_map_of_mem
    rw [S.finite v]
    refine Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [Irr.support_nu_real]
    exact Multiset.mem_map.mpr ⟨_, hl, rfl⟩
  have b := exponent_bound hs _ (σ.loc v).unitarizable_toIrr hg _ hm (dq.unramified l hl).1
  rwa [Letter.exp_shift, h0, zero_add] at b

theorem tame (S : CuspSupport σ) (hs : ∀ v : FinPlace F, SplitsUnitary v.Comp)
    (hr : Ramanujan F n)
    (ha : ∀ {m : ℕ} (π : HilbDual (MGL m (Adele F))), π.loc.SphericalAE)
    (hg : σ.loc.Generic) : Tame S := by
  have ht (i) : (S.D.τ i).loc.Tempered := by
    have : NeZero (S.D.s.size i) := ⟨(S.D.pos i).ne'⟩
    apply hr _ _ (S.D.τ i)
    exact_mod_cast S.D.s.size_le i
  have hg' (v : FinPlace F) : (σ.loc v).toIrr.Generic := by
    obtain ⟨ψ, hψ, h⟩ := (σ.loc v).rep.generic_nonarch.mp (hg v)
    exact ⟨ψ, hψ, (wh_ne_bot_iff_of_iso (σ.loc v).rep_toIrr).mpr h⟩
  apply assemble S ht _ hg'
  intro i
  obtain ⟨v, hp, hq⟩ := (Eventually.and (ha σ) (ha (S.D.τ i).base)).exists
  exact witness S v (hs v) hp (hg' v) i (ht i v) hq

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
