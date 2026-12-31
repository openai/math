module

public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.WD.String
public import OAI.NumberTheory.Langlands.FRep.Delta
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.WeilDescent
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.Recurrence
import OAI.NumberTheory.Langlands.Jordan.Nullity
import OAI.NumberTheory.Langlands.WD.TopBasic
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.WD.MapString
import OAI.NumberTheory.Langlands.StringHom
import OAI.NumberTheory.Langlands.MapWeil
import OAI.NumberTheory.Langlands.WD.MapOps
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Descend split pairs from rational Jordan data in positive degree after splitting inertia
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild

open FRep WeilDegree

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function

variable [IsAlgClosed k] {ι : AlgClosure ℚ →+* k}
  {E : IntermediateField ℚ (AlgClosure ℚ)}

omit [CharZero l] in
private lemma kernel_char (σ : l →+* k) (hs : ∀ x ∈ E, ι x ∈ Set.range σ)
    {X : FRep k W} (h : X.OpenKer) (hx : ∀ g, 0 < deg g → JordanOver ι E (X.ρ g))
    (b : ℕ) (g : W) :
    (K h b).char g ∈ Set.range σ := by
  classical
  have hr (a : W) (ha : 0 < deg a) : RootsOver ι E ((K h b).roots a) := by
    intro j hj
    have hh := hx a ha j hj
    have halg (x : k) (hm : x ∈ (K h b).roots a) : IsAlgebraic ℚ x := by
      apply hh.roots.algebraic
      by_contra hn
      have hp := Multiset.count_pos.mpr hm
      rw [kernel_count _ _ ha, Jordan.nullity_of_notMem _ _ hn] at hp
      exact lt_irrefl _ hp
    exact SameRoots.of_count halg halg fun x => by
      rw [kernel_count _ _ ha, kernel_count _ _ ha, hh.nullity]
  refine char_mem_subfield_of_bounded (K h b) σ.fieldRange ?_ ?_ g
  · intro i
    obtain ⟨x, hx, hx'⟩ := (rootsOver_iff_coeff ((K h b).charpoly_monic _)
      (IsAlgClosed.splits _)).mp (hr (frob W) (by simp)) i
    rw [hx']
    exact hs x hx
  · intro a ha _
    obtain ⟨x, hx, _⟩ := (hr a ha).self.sum
    rw [← sum_roots, hx]
    apply hs x
    apply mem_of_fixed_emb ι
    intro j hj
    obtain ⟨y, hy, hy'⟩ := (hr a ha j hj).sum
    obtain rfl := ι.injective (hx.symm.trans hy)
    exact hy'.symm.trans hx

lemma pair_descend {X : WD k W} (hx : X.Split)
    (hd : ∀ i g, 0 < deg g → JordanOver ι E ((X.top i).ρ g))
    (σ : l →+* k) (hs : ∀ x ∈ E, ι x ∈ Set.range σ)
    {Q : Type} [Group Q] [Finite Q]
    (π : inertia W →* Q) (hπ : Surjective π)
    (hker : π.ker ≤ (X.r.comp (inertia W).subtype).ρ.ker)
    (hδ : DeltaExpansion σ Q) :
    ∃ Z : WD l W, (Z.map σ).Iso X := by
  have hi (i : ℕ) : ∃ Y : FRep l W, (Y.map σ).Iso (X.top i) := by
    refine descend σ (X.openKer_top i) π hπ ?_ hδ (kernel_char σ hs _ (hd i))
    intro g hg
    have ht : X.r.TensorGenerated X.coinv := (TensorGenerated.refl X.r).quot _
    exact (ht.isSubquotient (X.isSubquotient_top i)).ker_le (x := g.val) (hker hg)
  choose Y hY using hi
  have ho (i : ℕ) : (Y i).OpenKer :=
    (openKer_map_iff σ).mp ((hY i).openKer.mpr (X.openKer_top i))
  refine ⟨WD.pi (fun i : Fin X.r.dim => WD.string (Y i) (ho i) i),
    (WD.map_pi_iso σ _).trans (WD.Iso.trans ?_ (WD.Iso.symm hx))⟩
  exact WD.Iso.pi fun i => (WD.map_string σ _ _ _).trans ((hY i).string _ _ _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild
