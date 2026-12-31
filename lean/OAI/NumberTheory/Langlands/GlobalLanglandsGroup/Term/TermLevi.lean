module

public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermBasic
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.Decompose

/-!
# Acting in one block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

variable (s)
variable {R : Type} [CommRing R]

def insertBlock (i : ι) : MGL (s.size i) R →* MGL n R :=
  s.block.comp (MonoidHom.mulSingle (fun i => MGL (s.size i) R) i)

lemma continuous_insert (i : ι) :
    Continuous (insertBlock s (R := Adele F) i) :=
  s.continuous_block.comp (continuous_mulSingle (A := fun i => MGL (s.size i) (Adele F)) i)

lemma rat_block (γ : ∀ i, MGL (s.size i) F) :
    rat (s.block γ) = s.block (fun i => rat (γ i)) :=
  s.map_block (algebraMap F (Adele F)) γ

lemma contra_insert (i : ι) (g : MGL (s.size i) R) :
    contragredient (insertBlock s i g) = insertBlock s i (contragredient g) := by
  change contragredient (s.block (Pi.mulSingle i g)) = s.block (Pi.mulSingle i _)
  rw [s.contragredient_block]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp
  · simp [e]

lemma swap_insert (i : ι) (g : MGL (s.size i) R) (k : ∀ j, MGL (s.size j) R) :
    insertBlock s i g * s.block k = s.block k * insertBlock s i ((k i)⁻¹ * g * k i) := by
  change s.block (Pi.mulSingle i g) * _ = _ * s.block (Pi.mulSingle i _)
  rw [← map_mul, ← map_mul]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp [mul_assoc]
  · simp [e]

variable {s}

lemma Invariant.block (h : Invariant π s L) (γ : ∀ i, MGL (s.size i) F) (v) :
    L (π.aρ (s.block (fun i => MGL.rat (γ i))) v) = L v := by
  rw [← rat_block]
  exact h.rat γ v

lemma Invariant.ins (h : Invariant π s L) (i : ι) (γ : MGL (s.size i) F) (v) :
    L (π.aρ (insertBlock s i (MGL.rat γ)) v) = L v := by
  have e : insertBlock s i (MGL.rat γ) =
      s.block (fun j => MGL.rat ((Pi.mulSingle i γ : ∀ k, MGL (s.size k) F) j)) := by
    change s.block (Pi.mulSingle i (MGL.rat γ)) = _
    congr 1
    funext j
    by_cases e : j = i
    · subst j; simp
    · simp [e]
  rw [e, h.block]

lemma conj_lower_block (k : ∀ i, MGL (s.size i) R)
    {u} (hu : u ∈ s.lowerUnipotent R) :
    s.block k * u * (s.block k)⁻¹ ∈ s.lowerUnipotent R := by
  rw [s.mem_lowerUnipotent_iff_contragredient] at hu ⊢
  rw [map_mul, map_mul, map_inv, s.contragredient_block]
  exact s.conj_mem_unipotent (s.block_mem_parabolic _) hu

lemma Invariant.unip_after (h : Invariant π s L) (k : ∀ i, MGL (s.size i) (Adele F))
    {u} (hu : u ∈ s.lowerUnipotent (Adele F)) (v) :
    L (π.aρ (s.block k) (π.aρ u v)) = L (π.aρ (s.block k) v) := by
  rw [← h.unip _ (conj_lower_block k hu) (π.aρ (s.block k) v),
    ← HilbRep.aρ_mul, ← HilbRep.aρ_mul, inv_mul_cancel_right]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
