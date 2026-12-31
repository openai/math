module

public import OAI.NumberTheory.Langlands.WireSys.Cooling
public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.NumberTheory.Langlands.CocycleUL
import OAI.NumberTheory.Langlands.ConnectorSplitting
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Draining to an asymptotically free endpoint

Given the cooling property, connect a fixed left cocycle to varying right ones
which are asymptotically free, by tight edges. Then

* the left cocycle splits in the ambient system;
* right splittings (if available with the edges) are asymptotically free as well.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Ac
attribute [local instance 90] polishSpace_of_lc

variable {C : Ac} [Tensor C] {M : WireSys C}
    {P : M.Tariff} {X : C}
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]

namespace Cooling

variable {U : UFrame ℕ} (K : Cooling P U)

public theorem splitW {p : K.B.Label (X ⊗ₒ X) G}
    (hp : K.B.IsCocycle X p) (h : K.W.HasLabel p) :
    ∃ u, K.B.Splits X p u ∧ K.W.HasLabel u := by
  obtain ⟨p,rfl⟩ := h.exists_lift
  obtain ⟨u,hu⟩ := K.split G X p (K.W.incl.label_isCocycle.mp hp)
  exact ⟨_, hu.emb K.W.incl, Sub.hasLabel_incl u⟩

omit [Group G] [TopologicalSpace G] [IsCompactLie G] [BorelSpace G]

theorem rep_diag (m : M.Label X G) :
    K.Q.RepLabel (fun _ ↦ m) (K.V.incl.label (K.diag.label m)) := by
  rw [← Emb.comp_label, K.incl_diag, K.Q.repLabel_diag_iff]
  exact fun _ ↦ tendsto_const_nhds

theorem rep_tight (m : ℕ → M.Label X G) {μ : Measure G} [IsFiniteMeasure μ]
    (hl : ∀ n, (m n).law = μ) (ht : ∀ s, P.Tight U.f (fun n ↦ (m n).cell s)) :
    ∃ v, K.Q.RepLabel m (K.V.incl.label v) := by
  obtain ⟨u,h,-⟩ := K.Q.exists_repLabel_of_law m (.of_forall hl)
  have : K.V.HasLabel u := fun s ↦ h s ▸ K.tight _ (ht s)
  obtain ⟨v,rfl⟩ := this.exists_lift
  exact ⟨v,h⟩

theorem free_iff {m : ℕ → M.Label X G} {v}
    (h : K.Q.RepLabel m (K.V.incl.label v)) :
    (∀ s, P.Free U.f (fun n ↦ (m n).cell s)) ↔ K.W.HasLabel (K.g.label v) :=
  forall_congr' fun s ↦ K.free_test _ _ (h s)

end Cooling

public theorem Tariff.Tight.mono {l l' : Filter ℕ} {m : ℕ → M.pred X}
    (h : P.Tight l m) (hl : l' ≤ l) : P.Tight l' m :=
  fun ε hε ↦ let ⟨t,ht⟩ := h ε hε; ⟨t,ht.filter_mono hl⟩

namespace Tariff.CanCool

variable (k : P.CanCool)
include k

public theorem splits
    (p : M.Label (X ⊗ₒ X) G) (q r : ℕ → M.Label (X ⊗ₒ X) G)
    (hq : ∀ n, M.Balanced X (q n)) (hr : ∀ n, (r n).law = haarProb G)
    (hc : ∀ n, M.Connects X X p (q n) (r n))
    (hf : ∀ s, P.Free atTop (fun n ↦ (q n).cell s))
    (ht : ∀ s, P.Tight atTop (fun n ↦ (r n).cell s)) :
    M.CanSplit X p := by
  obtain ⟨K,hK⟩ := k p UFrame.omega UFrame.omega_le_atTop
  obtain ⟨q',qa⟩ := K.rep_tight q (fun n ↦ (hq n).law)
    (fun s ↦ (hf s).tight.mono UFrame.omega_le_atTop)
  obtain ⟨r',ra⟩ := K.rep_tight r hr (fun s ↦ (ht s).mono UFrame.omega_le_atTop)
  have hpos := (K.Q.diag.mass_eq X) ▸ (hq 0).pos
  have qb := (K.V.incl.label_isCocycle.mp (qa.isCocycle hpos
    (.of_forall fun n ↦ (hq n).toIsCocycle))).emb K.g
  have rb := (K.V.incl.label_connects.mp
    ((K.rep_diag p).connects qa ra (.of_forall hc))).emb K.g
  obtain ⟨_,hu,-⟩ := K.splitW qb ((K.free_iff qa).mp
    (fun s ↦ Tendsto.mono_left (hf s) UFrame.omega_le_atTop))
  apply hK
  rw [Emb.comp_label]
  exact rb.canSplit ⟨_,hu⟩ qb.pos

public theorem free [M.Independent] [M.Complete] (hX : 0 < M.mass X)
    (u : M.Label X G) (v : ℕ → M.Label X G)
    (hv : ∀ n, (v n).law = haarProb G)
    (hr : ∀ n, (u.cross (v n)).law = haarProb G)
    (hq : ∀ n, (v n).edge.law = haarProb G)
    (hf : ∀ s, P.Free atTop (fun n ↦ (v n).edge.cell s))
    (ht : ∀ s, P.Tight atTop (fun n ↦ (u.cross (v n)).cell s)) (s) :
    P.Free atTop (fun n ↦ (v n).cell s) := by
  apply (tendsto_iff_ultrafilter ..).mpr
  intro U hU
  obtain ⟨K,-⟩ := k u.edge ⟨U⟩ hU
  obtain ⟨q,qa⟩ := K.rep_tight _ hq (fun s ↦ (hf s).tight.mono hU)
  obtain ⟨r,ra⟩ := K.rep_tight _ hr (fun s ↦ (ht s).mono hU)
  obtain ⟨a,ha,-⟩ := K.Q.exists_repLabel_of_law v (.of_forall hv)
  have pos : 0 < K.A.mass X := (K.Q.diag.mass_eq X) ▸ hX
  have cr := (K.rep_diag u).eq_cross ha ra
  have rv : K.V.HasLabel a := Sub.hasLabel_of_cross_right
    (cr ▸ K.V.hasLabel_incl r) (K.V.hasLabel_incl (K.diag.label u)) pos
  obtain ⟨b,rfl⟩ := rv.exists_lift
  have hb := (K.V.incl.label_splits.mp (ha.eq_cross ha qa)).emb K.g
  have qb := hb.isCocycle (show 0 < K.B.mass X by rw [← K.g.mass_eq]; exact pos)
  obtain ⟨v',hv',hW⟩ := K.splitW qb ((K.free_iff qa).mp
    (fun s ↦ Tendsto.mono_left (hf s) hU))
  obtain ⟨g,hg⟩ := hv'.exists_shift hb qb.pos
  exact (K.free_iff ha).mpr (hg ▸ hW.shift g) s

end OAI.NumberTheory.Langlands.WireSys.Tariff.CanCool
