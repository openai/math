module
public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic

/-!
# Existence of assembly

If the stages asymptotically capture full mass through all refinements,
and Climb applies to them, the assembly exists. We also include the
converse mass assertion.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Mask Filter

variable {C : Ac} [Abel C] [Measured C] {M : Type*} [GeneralizedBooleanAlgebra M]
  {Ω : M} {V X : C} {K : M → Sb V} {μ : M → ℝ}

/-- Criterion for existence of assembly, in terms of masks only. -/
public structure Captures (Ω : M) (K : M → Sb V) (μ : M → ℝ) : Prop
    extends MaskBound K μ where
  rich : ∀ ε > 0, ∃ p : Finpartition Ω, ∀ q, ∀ h : q ≤ p,
    μ Ω - ε ≤ (len C).rk (Stage.refineMap anti h)

theorem exists_of_legs (h : MaskBound K μ) (g : ∀ p : Finpartition Ω, Mor (Stage K p) X)
    (hs : ∀ p q hqp, Stage.refineMap h.anti hqp ≫ₐ g q = g p) (hX : len C X = μ Ω)
    (hr : ∀ ε > 0, ∃ p, μ Ω - ε ≤ (len C).rk (g p)) :
    ∃ b : M → Mor V X, Assembly Ω K μ b := by
  choose r hr' using fun a => (eventually_decides Ω a).exists
  let b := fun a => Stage.send K (r a) a ≫ₐ g (r a)
  have hb (a) {p : Finpartition Ω} (hp : Decides p a) :
      b a = Stage.send K p a ≫ₐ g p := by
    obtain ⟨q,hqr,hqp⟩ := exists_le_le (r a) p
    unfold b
    rw [← hs _ _ hqr, ← Mor.seq_assoc, Stage.send_refine _ _ (hr' _),
      ← hs _ _ hqp, ← Mor.seq_assoc, Stage.send_refine _ _ hp]
  refine ⟨b,{ h with
    attains := hX
    add := ⟨by simp [b,Stage.send_bot], ?_⟩
    supp := ?_
    kill := fun a => (Stage.kill h.anti ..).trans (Mor.ker_le_seq ..)
    generates := ?_
  }⟩
  · intro x y d
    obtain ⟨p,hxy,hx,hy⟩ := ((eventually_decides Ω (x ⊔ y)).and
      ((eventually_decides Ω x).and (eventually_decides Ω y))).exists
    rw [hb _ hxy, Stage.send_add _ hx d, hb _ hx, hb _ hy, Mor.add_seq]
  · intro a
    obtain ⟨p,ha,hb'⟩ := ((eventually_decides Ω a).and (eventually_decides Ω (Ω ⊓ a))).exists
    rw [hb _ hb', Stage.send_supp, hb _ ha]
  · intro S hS
    apply (len_faithful C).sb_eq le_top
    rw [Length.sb_top]
    refine le_antisymm ((len C).sb_le _) (le_of_forall_pos_le_add fun ε he => ?_)
    obtain ⟨p,hp⟩ := hr ε he
    have : (g p).range ≤ S := Stage.range_le fun i hi => by
      rw [← hb i (decides_part hi)]
      exact hS i
    rw [hX, ← sub_le_iff_le_add]
    exact hp.trans ((len C).sb_mono this)

variable [LengthComplete C]

public theorem Captures.exists_assembly (h : Captures Ω K μ)
    {P : C → Prop} (hc : Climb (len C) P)
    (hp : ∀ p : Finpartition Ω, P (Stage K p)) :
    ∃ (X : C) (b : M → Mor V X), Assembly Ω K μ b := by
  obtain ⟨X,g,hX,hs,hr⟩ := hc.directed (I := (Finpartition Ω)ᵒᵈ) (μ Ω)
    (Stage K) hp h.stage_le
    (fun _ _ => Stage.refineMap h.anti) (Stage.refine_id _)
    (fun _ _ _ => Stage.refine_seq _) h.rich
  exact ⟨X, exists_of_legs h.toMaskBound g hs hX hr⟩

public theorem Assembly.captures {b : M → Mor V X} (h : Assembly Ω K μ b) :
    Captures Ω K μ where
  toMaskBound := h.toMaskBound
  rich ε he := by
    obtain ⟨p,hp⟩ := (h.tendsto_leg_rk.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
    refine ⟨p, fun q hqp => hp.le.trans ?_⟩
    rw [← h.refine_leg h.anti hqp]
    exact (len C).rk_seq_le_left ..

end OAI.NumberTheory.Langlands.LatticeModifications
