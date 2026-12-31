module
import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.LatticeModifications.Sum

/-!
# Assembly arrows, mask action
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} {M : Type*} {V W X Y : C}

/-- Action at an assembly, determined by compatibility with contributions.
Works also in categories of bundles. -/
@[expose] def act (b : M → Mor V X) (g : M → Mor W Y) (f : Mor V W) : Mor X Y :=
  Mor.extendFamily b fun i => f ≫ₐ g i

variable [GeneralizedBooleanAlgebra M]

/-- Projector of a mask at an assembly. -/
@[expose] def projector (b : M → Mor V X) (a : M) : Mor X X :=
  Mor.extendFamily b fun i => b (a ⊓ i)

namespace Assembly

variable [Abel C] [Measured C] [LengthComplete C] {Ω : M}
  {K : M → Sb V} {L : M → Sb W} {μ ν : M → ℝ}
  {b : M → Mor V X} {g : M → Mor W Y}
  (h : Assembly Ω K μ b)
include h

theorem comm (hg : Assembly Ω L ν g) {f : Mor V W}
    (hf : ∀ i, f.push (K i) ≤ L i) (a : M) :
    b a ≫ₐ act b g f = f ≫ₐ g a :=
  h.extend (hg.pre f hf) _

theorem epic (hg : Assembly Ω L ν g) {f : Mor V W}
    (hf : ∀ i, f.push (K i) ≤ L i) (he : f.Epic) :
    (act b g f).Epic := by
  rw [Mor.epic_iff_range]
  apply hg.generates
  intro i
  rw [← he.range_seq (g i), ← h.comm hg hf i]
  exact Mor.range_seq_le ..

theorem act_id : act b b (aid V) = aid X :=
  h.ext fun a => by rw [h.comm h (by simp), Mor.aid_seq, Mor.seq_aid]

theorem act_seq (hg : Assembly Ω L ν g) {U Z : C}
    {k : M → Sb U} {t : M → Mor U Z} {ρ : M → ℝ} (ht : Assembly Ω k ρ t)
    {f : Mor V W} {f' : Mor W U} (hf : ∀ i, f.push (K i) ≤ L i)
    (hf' : ∀ i, f'.push (L i) ≤ k i) :
    act b t (f ≫ₐ f') = act b g f ≫ₐ act g t f' := by
  refine h.ext fun a => ?_
  rw [← Mor.seq_assoc, h.comm hg hf, Mor.seq_assoc, hg.comm ht hf', h.comm ht, Mor.seq_assoc]
  intro i
  rw [Mor.seq_push]
  exact (Mor.push_mono _ (hf i)).trans (hf' i)

/-- Restrict contributions to a submask. -/
theorem seq_projector (a i : M) : b i ≫ₐ projector b a = b (a ⊓ i) :=
  h.extend (h.cut h.anti a Ω inf_le_left) _

theorem projector_seq (a c : M) : projector b a ≫ₐ projector b c = projector b (a ⊓ c) :=
  h.ext fun i => by rw [← Mor.seq_assoc, h.seq_projector, h.seq_projector, h.seq_projector,
    ← inf_assoc, inf_comm c a]

theorem projector_add : Mask.Add (projector b) where
  bot := h.ext fun i => by rw [h.seq_projector, bot_inf_eq, h.add.bot, Mor.seq_zero]
  add _ _ d := h.ext fun i => by
    rw [h.seq_projector, Mor.seq_add, h.seq_projector, h.seq_projector, inf_sup_right]
    exact h.add.add ((d.mono_left inf_le_left).mono_right inf_le_left)

theorem projector_supp (a : M) : projector b (Ω ⊓ a) = projector b a :=
  h.ext fun i => by rw [h.seq_projector, h.seq_projector, inf_assoc, h.supp]

theorem projector_one : projector b Ω = aid X :=
  h.ext fun i => by rw [h.seq_projector, h.supp, Mor.seq_aid]

omit [LengthComplete C] in
theorem range_le {f : Mor X Y} {S : Sb Y} (hf : ∀ a, (b a ≫ₐ f).range ≤ S) :
    f.range ≤ S := by
  rw [← Mor.push_top, Mor.push_le_iff]
  exact (h.generates _ fun a => by rw [← Mor.push_le_iff, ← Mor.range_seq]; exact hf a).ge

theorem projector_le (a : M) : (len C).rk (projector b a) ≤ μ (Ω ⊓ a) := by
  refine (rk_mono ?_).trans ((h.cut h.anti a _ le_rfl).span_le h.toMaskBound)
  exact h.range_le (fun i => by rw [h.seq_projector]; exact le_iSup (fun j => (b (a ⊓ j)).range) i)

theorem projector_rk (a : M) : (len C).rk (projector b a) = μ (Ω ⊓ a) := by
  have ha := h.projector_add.split Ω a
  rw [h.projector_one, h.projector_supp] at ha
  have hc := h.projector_le (Ω \ a)
  rw [inf_eq_right.mpr sdiff_le] at hc
  have hl := (len C).rk_add_le (projector b (Ω \ a)) (projector b a)
  rw [← ha, Length.rk_aid, h.attains, h.mass.split Ω a] at hl
  exact le_antisymm (h.projector_le _) (by linarith)

theorem beta_le (a : M) : (len C).rk (b a) ≤ μ (Ω ⊓ a) := by
  have hl := (len C).rk_seq_le_right (b a) (projector b a)
  rwa [h.seq_projector, inf_idem, h.projector_rk] at hl

theorem leg_rank (p : Finpartition Ω) :
    (len C).rk (h.leg p) = ∑ i ∈ p.parts, (len C).rk (b i) := by
  rw [Stage.rk_eq]
  · exact Finset.sum_congr rfl fun _ hi => by rw [h.send_leg_part hi]
  intro i hi
  refine ⟨projector b i, ?_,fun j hj hne => ?_⟩
  · rw [h.send_leg_part hi, h.seq_projector, inf_idem]
  · have hd : Disjoint i j := p.disjoint hi hj hne.symm
    rw [h.send_leg_part hj, h.seq_projector, hd.eq_bot, h.add.bot]

open Filter Topology in
theorem separate :
    Tendsto (fun p : Finpartition Ω => ∑ i ∈ p.parts, (μ i - (len C).rk (b i))) atBot (𝓝 0) := by
  simp only [Finset.sum_sub_distrib, h.mass.sum_parts, ← h.leg_rank]
  simpa using (tendsto_const_nhds (x := μ Ω)).sub h.tendsto_leg_rk

theorem ker_eq (hk : Resolves K) {a : M} (ha : a ≤ Ω) :
    (b a).ker = K a := by
  refine le_antisymm ?_ (h.kill _)
  simpa [inf_eq_right.mpr ha] using
    h.ker_le hk (f := aid V) (by simp) a

theorem leg_monic (hk : Resolves K) (p : Finpartition Ω) : (h.leg p).Monic := by
  apply (len_faithful C).monic_of_rk
  rw [h.leg_rank, Stage, Length.apply_bipro]
  rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun i => len C (K i).quot)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Length.rk_eq_quot_ker, h.ker_eq hk (p.le hi)]

end Assembly
end OAI.NumberTheory.Langlands.LatticeModifications
