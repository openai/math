module
import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyStage
public import OAI.NumberTheory.Langlands.ClimbDirected

/-!
# Universal property, and approximation by stages
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac RankMetric
open Mask bip Filter Topology

variable {C : Ac} [Abel C] {M : Type*} [GeneralizedBooleanAlgebra M]
  {Ω : M} {U V X Y : C} {K : M → Sb V} {μ : M → ℝ}
  {b : M → Mor V X} {g : M → Mor V Y}

namespace Contrib

theorem seq (h : Contrib Ω K b) (f : Mor X Y) :
    Contrib Ω K (fun a => b a ≫ₐ f) :=
  ⟨h.add.comp (Mor.postHom f), fun _ => by rw [h.supp],
    fun _ => (h.kill _).trans (Mor.ker_le_seq ..)⟩

theorem pre (h : Contrib Ω K b) (f : Mor U V) {L : M → Sb U}
    (hf : ∀ a, f.push (L a) ≤ K a) :
    Contrib Ω L (fun a => f ≫ₐ b a) :=
  ⟨h.add.comp (Mor.preHom f), fun _ => by rw [h.supp],
    fun a => by rw [Mor.ker_seq]; exact Mor.push_le_iff.mp ((hf a).trans (h.kill a))⟩

theorem bip (h : Contrib Ω K b) (h' : Contrib Ω K g) :
    Contrib Ω K (fun a => lift (b a) (g a)) where
  add := ⟨by apply bip.ext_in <;> simp [h.add.bot,h'.add.bot],
    fun _ _ d => by apply bip.ext_in <;> simp [Mor.add_seq,h.add.add d,h'.add.add d]⟩
  supp _ := by rw [h.supp,h'.supp]
  kill a := by
    intro x hx
    rw [Mor.mem_ker, lift_apply, Mor.mem_ker.mp (h.kill a hx), Mor.mem_ker.mp (h'.kill a hx)]
    simp

theorem cut (h : Contrib Ω K b) (m : Antitone K)
    (c Ω' : M) (h' : Ω ⊓ c ≤ Ω') :
    Contrib Ω' K (fun a => b (c ⊓ a)) where
  add := h.add.inf c
  supp a := by rw [← h.supp (c ⊓ (Ω' ⊓ a)), ← inf_assoc, ← inf_assoc,
    inf_eq_left.mpr h', inf_assoc, h.supp]
  kill a := (m inf_le_right).trans (h.kill _)

end Contrib

variable [Measured C]

theorem MaskBound.stage_le (h : MaskBound K μ) (p : Finpartition Ω) :
    len C (Stage K p) ≤ μ Ω := by
  rw [Stage, Length.apply_bipro]
  refine (Finset.sum_le_sum (fun i _ => h.bound i.val)).trans ?_
  simp [Finset.sum_attach, h.mass.sum_parts]

theorem Assembly.ext (h : Assembly Ω K μ b) {f f' : Mor X Y}
    (he : ∀ a, b a ≫ₐ f = b a ≫ₐ f') : f = f' := by
  have hg := h.generates (f - f').ker (fun a => by
    rw [Mor.range_le_ker_iff, Mor.seq_sub, he, sub_self])
  exact Mor.ext fun x => by
    simpa [sub_eq_zero] using hg.ge (Sb.mem_top x)

variable [LengthComplete C]

theorem Contrib.tendsto_leg (h : Contrib Ω K b) (m : Antitone K) :
    Tendsto (fun p => (h.leg p).range) atBot (𝓝 (⨆ a, (b a).range)) := by
  have : (⨆ a, (b a).range) = ⨆ p, (h.leg p).range := by
    refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun p =>
      h.leg_range_le (fun i _ => le_iSup (fun j => (b j).range) i))
    obtain ⟨p,hp⟩ := (eventually_decides Ω a).exists
    rw [← h.send_leg hp]
    exact le_iSup_of_le p (Mor.range_seq_le ..)
  rw [this]
  exact tendsto_atBot_iSup (h.leg_anti m)

theorem Contrib.span_le (h : Contrib Ω K b) (H : MaskBound K μ) :
    rk (⨆ a, (b a).range) ≤ μ Ω :=
  le_of_tendsto ((continuous_rk.tendsto _).comp (h.tendsto_leg H.anti))
    (Eventually.of_forall fun p => ((len C).rk_le_src _).trans (H.stage_le p))

namespace Assembly

variable (h : Assembly Ω K μ b)
include h

theorem span : (⨆ a, (b a).range) = ⊤ :=
  h.generates _ fun a => le_iSup (fun i => (b i).range) a

theorem tendsto_leg_range :
    Tendsto (fun p => (h.leg p).range) atBot (𝓝 ⊤) :=
  h.span ▸ h.tendsto_leg h.anti

theorem tendsto_leg_rk : Tendsto (fun p => (len C).rk (h.leg p)) atBot (𝓝 (μ Ω)) := by
  rw [← h.attains, ← Sb.rk_top]
  exact (continuous_rk.tendsto _).comp h.tendsto_leg_range

theorem tendsto_stage_len : Tendsto (fun p : Finpartition Ω => len C (Stage K p)) atBot (𝓝 (μ Ω)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h.tendsto_leg_rk tendsto_const_nhds
    (fun _ => (len C).rk_le_src _) h.stage_le

/-- Universal property. -/
theorem extend (h' : Contrib Ω K g) (a : M) :
    b a ≫ₐ Mor.extendFamily b g = g a := by
  let R := ⨆ a, (lift (b a) (g a)).range
  have hr : rk R ≤ len C X := h.attains.symm ▸ (h.bip h').span_le h.toMaskBound
  have hr' (i : M) : (lift (b i) (g i)).range ≤ R :=
    le_iSup (fun a => (lift (b a) (g a)).range) _
  have hd : fst.push R = ⊤ :=
    h.generates _ (fun i => by
      rw [← lift_fst (b i) (g i), Mor.range_seq]
      exact Mor.push_mono _ (hr' i))
  obtain ⟨f,hf⟩ := (Sb.isGraph_of_rk hr hd).exists_graph
  suffices hex : ∃ f : Mor X Y, ∀ i, b i ≫ₐ f = g i from Classical.epsilon_spec hex a
  refine ⟨f, fun i => Mor.ext fun x => ?_⟩
  have : lift (b i) (g i) x ∈ f.graph := hf.symm ▸ hr' i ⟨x,rfl⟩
  simpa using this

end Assembly
end OAI.NumberTheory.Langlands.LatticeModifications
