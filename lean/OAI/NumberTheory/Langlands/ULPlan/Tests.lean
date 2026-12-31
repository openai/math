module

public import OAI.NumberTheory.Langlands.UFrame.Filter
public import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tests on measured steps
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter UFrame
open scoped Ac Topology
universe u v

namespace ULPlan

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
  [Serre.Available.{max u v}] (P : ULPlan U C)
  (X Y Z : P.cat) {A : I → Type*}

theorem ctest_iso (f : ∀ i, A i → Mor (X.rep i) (Y.rep i)) :
    U.CTest (fun a => (P.map X Y (fun i => f i (a i))).IsIso) := by
  simp only [Mor.isIso_iff]
  apply CTest.and
  · refine CTest.of_tendsto U
      (fun i a => (P.weight i).eGap (f i a).ker ⊥) (l := 𝓝 0) ?_
    intro a
    rw [Mor.monic_iff_ker, ← P.sub_ker, ← le_bot_iff, ← P.sub_bot, P.sub_le_iff]
  · refine CTest.of_tendsto U
      (fun i a => (P.weight i).eGap ⊤ (f i a).range) (l := 𝓝 0) ?_
    intro a
    rw [Mor.epic_iff_range, ← P.sub_range, ← top_le_iff, ← P.sub_top, P.sub_le_iff]

omit [Serre.Available] in
private lemma seq_graph {D : Ac} [Abel D] {S T V : D}
    (a : Mor S T) (b : Mor S V) (f : Mor T V) :
    a ≫ₐ f = b ↔ (bip.lift a b).range ≤ f.graph := by
  have h (x : El S) : (bip.lift a b) x ∈ f.graph ↔ (a ≫ₐ f) x = b x := by
    rw [Mor.mem_graph, bip.lift_apply, bip.fst_pair, bip.snd_pair, Mor.seq_apply]
  constructor
  · rintro e _ ⟨x,rfl⟩
    exact (h x).mpr (by rw [e])
  · exact fun le => Mor.ext fun x => (h x).mp (le ⟨x,rfl⟩)

theorem ctest_seq (f : Mor Y Z)
    (a : ∀ i, A i → Mor (X.rep i) (Y.rep i))
    (b : ∀ i, A i → Mor (X.rep i) (Z.rep i)) :
    U.CTest (fun x => P.map X Y (fun i => a i (x i)) ≫ₐ f = P.map X Z fun i => b i (x i)) := by
  obtain ⟨s,hs⟩ := P.sub_surjective _ f.graph
  refine CTest.of_tendsto U
    (fun i x => (P.weight i).eGap (bip.lift (a i x) (b i x)).range (s i)) (l := 𝓝 0) ?_
  intro x
  rw [seq_graph, ← hs, ← P.map_lift, ← P.sub_range, P.sub_le_iff]

omit [Serre.Available] in
private lemma limit_ae {B : Type*} [TopologicalSpace B] [T1Space B]
    [FirstCountableTopology B] (hn : ¬U.CI) {f : I → B} {b : B}
    (h : Tendsto f U.f (𝓝 b)) :
    ∀ᶠ i in U.f, f i = b := by
  obtain ⟨s,hs⟩ := (𝓝 b).exists_antitone_basis
  have all : ∀ᶠ i in U.f, ∀ n, f i ∈ s n :=
    U.eventually_omega_of_not_ci hn fun n => h (hs.toHasBasis.mem_iff.mpr ⟨n, trivial, le_rfl⟩)
  filter_upwards [all] with i hi
  by_contra ne
  obtain ⟨n,-,sub⟩ := hs.toHasBasis.mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (show b ∈ {f i}ᶜ from Ne.symm ne))
  exact sub (hi n) rfl

variable (hn : ¬U.CI) (hf : ∀ i, (P.weight i).Faithful)
include hn hf

theorem sub_le_nonci {s t : ∀ i, Sb (X.rep i)}
    (h : P.sub X s ≤ P.sub X t) :
    ∀ᶠ i in U.f, s i ≤ t i :=
  (limit_ae hn ((P.sub_le_iff X s t).mp h)).mono fun i hi => (hf i).eGap_eq_zero.mp hi

theorem map_eq_nonci {f g : ∀ i, Mor (X.rep i) (Y.rep i)}
    (h : P.map X Y f = P.map X Y g) :
    ∀ᶠ i in U.f, f i = g i :=
  (limit_ae hn ((P.map_eq_iff X Y f g).mp h)).mono fun i hi =>
    sub_eq_zero.mp ((hf i).rk_eq_zero.mp hi)

theorem iso_nonci {f : ∀ i, Mor (X.rep i) (Y.rep i)}
    (h : (P.map X Y f).IsIso) :
    ∀ᶠ i in U.f, (f i).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range, ← le_bot_iff,
      ← top_le_iff, ← P.sub_ker, ← P.sub_range, ← P.sub_bot, ← P.sub_top] at h
  filter_upwards [P.sub_le_nonci _ hn hf h.1, P.sub_le_nonci _ hn hf h.2] with i m e
  exact (Mor.monic_iff_ker.mpr (bot_unique m)).isIso (Mor.epic_iff_range.mpr (top_unique e))

theorem map_nonci (f : Mor X Y) : ∃ g, P.map X Y g = f := by
  obtain ⟨A,a,b,ha,hab⟩ := P.roof f
  have hsol : ∀ᶠ i in U.f, ∃ g, a i ≫ₐ g = b i := by
    filter_upwards [P.iso_nonci _ _ hn hf ha] with i hi
    exact ⟨hi.iso.inv ≫ₐ b i,
      show hi.iso.hom ≫ₐ _ = _ by rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]⟩
  obtain ⟨g,hg⟩ := U.eventually_exists.mp hsol
  refine ⟨g, ?_⟩
  rw [← ha.cancel_left, hab, ← P.map_seq]
  exact P.map_congr_ae _ _ hg

end ULPlan
end OAI.NumberTheory.Langlands
