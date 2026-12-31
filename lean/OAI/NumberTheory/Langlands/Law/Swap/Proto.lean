module

public import OAI.NumberTheory.Langlands.Twin
public import OAI.NumberTheory.Langlands.Law.Swap.Recover
public import OAI.NumberTheory.Langlands.Law.Swap.Wrap
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Exchange precursors

Instead of near-graph we require both the projections and single-leg
parts to be balanced with error small relative to the gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Port

variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {D X Y : A}
local notation "ν" => Length.sb (len A)

/-- Balanced cut at a port. Error not divided by length of X. -/
def Flat (p : Port D X) (U : Sb X) (r : ℝ) : Prop :=
  ∀ (K : A), 0 < len A K → ∀ (V : Sb (D ⊗ₒ K)),
    ν ((inl X K).sub U ⊓ (p.tensor (refl K)).sub V) ≤
    ν V / len A (D ⊗ₒ K) * ν ((inl X K).sub U) + r * len A K

theorem Flat.mono {p : Port D X} {U : Sb X} {r s : ℝ}
    (h : Flat p U r) (le : r ≤ s) : Flat p U s :=
  fun K k V => (h K k V).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le k.le))

theorem Flat.along {p : Port D X} {U : Sb X} {r : ℝ}
    (h : Flat p U r) (e : IsoA X Y) :
    Flat (p.trans (ofIso e)) (e.hom.push U) r := by
  intro K k V
  let d := e.tensor (.refl K)
  have h₁ : (inl X K).trans (ofIso d) = (ofIso e).trans (inl ..) := by
    unfold d
    rw [ofIso_tensor, inl_trans_tensor]
  have h₂ : (p.tensor (refl K)).trans (ofIso d) =
      (p.trans (ofIso e)).tensor (refl K) := by
    unfold d
    rw [ofIso_tensor, tensor_trans_tensor, ofIso_refl, trans_refl]
  rw [← sub_ofIso, ← sub_trans, ← h₁, ← h₂, sub_trans, sub_trans, ← Port.sub_inf]
  simp only [sub_ofIso, (len A).sb_push_monic d.hom_monic]
  exact h K k V

variable {ι : Type} {H : Bool → A}

def Quiet (op : ∀ s, ι → Mor (H s) (H s)) (p : ∀ s, Port (double H s) X)
    (J : Twin X) (r : ℝ) : Prop :=
  ∀ g, defect J (slotMap op p g) ≤ r

structure Bridge (op : ∀ s, ι → Mor (H s) (H s)) (p : ∀ s, Port (double H s) X)
    (J : Twin X) (δ : ℝ) : Prop where
  gap_pos : 0 < gap J
  proj (s) : Flat (p s) (project J s) (δ * gap J)
  ker (s) : Flat (p s) (single J s) (δ * gap J)
  quiet : Quiet op p J (δ * gap J)

variable {op : ∀ s, ι → Mor (H s) (H s)}
  {p : ∀ s, Port (double H s) X} {J : Twin X}

omit [TensorMeasured A] in
theorem Quiet.along {r : ℝ} (h : Quiet op p J r) (e : Bool → IsoA X Y) :
    Quiet op (fun s => (p s).trans (ofIso (e s))) (J.move e) r := by
  intro g
  refine le_trans (defect_push J (bipro.iso e).hom _ _ ?_) (h g)
  simp [slotMap, bipro.map_seq_map, insert_trans, insert_ofIso]

theorem Bridge.along {δ : ℝ} (h : Bridge op p J δ) (e : Bool → IsoA X Y) :
    Bridge op (fun s => (p s).trans (ofIso (e s))) (J.move e) δ where
  gap_pos := by rw [Twin.gap_move]; exact h.gap_pos
  proj s := by rw [Twin.gap_move,Twin.project_move]; exact (h.proj s).along _
  ker s := by rw [Twin.gap_move,Twin.single_move]; exact (h.ker s).along _
  quiet := by rw [Twin.gap_move]; exact h.quiet.along e

namespace Kit
open Ctx

variable [QLinear A] (K : Kit op)

def Proto (δ : ℝ) : Prop :=
  ∃ T : Word, UsesSeed T ∧ 0 < len A (K.obj T) ∧
    ∃ (p : Posts T) (J : Twin (K.obj T)),
      K.Can J ∧ Bridge op (K.chairs p) J δ

variable {T : Word} (b : Bus (K.obj T) X) (q : Posts T)
  (seed : UsesSeed T) (xp : 0 < len A X)
  (can : ∀ (S : Syntax (K.obj T)), K.Allows S → S.Sees (b.many Bool) J)

include seed xp can in
private theorem extend :
    ∃ (R : Word) (r : Posts R) (e : IsoA X (K.obj R)),
      UsesSeed R ∧ 0 < len A (K.obj R) ∧
      K.Can (J.move (fun _ => e)) ∧
      (fun s => ((K.chairs q s).trans b.port).trans (ofIso e)) = K.chairs r := by
  have : Nonempty b.cell := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    rw [(len A).iso b.iso] at xp
    let := Fintype.ofFinite b.cell
    rw [copies, Length.apply_bipro] at xp
    simp at xp
  let R := (leaf (.scalar b.cell)).pair T
  obtain ⟨z⟩ := seed
  refine ⟨R,fun s => (q s).trans (.inr ..), b.wrap, ⟨z.trans (.inr ..)⟩,
    by rwa [← (len A).iso b.wrap], K.can_wrap b J can, ?_⟩
  funext s
  rw [trans_assoc, Bus.wrap_port]
  unfold chairs seat
  rw [Emb.port_trans, Emb.port_inr]

include seed xp can

theorem proto_wrap {δ} (g : Bridge op (fun s => (K.chairs q s).trans b.port) J δ) :
    K.Proto δ := by
  obtain ⟨R,r,e,u,pos,h,c⟩ := K.extend b q seed xp can
  exact ⟨R,u,pos,r,_,h, c ▸ g.along _⟩

theorem finish_wrap {ε}
    (h : Full J (ε * len A X))
    (g : Quiet op (fun s => (K.chairs q s).trans b.port) J (ε * len A X)) :
    K.Finish ε := by
  obtain ⟨R,r,e,u,pos,t,c⟩ := K.extend b q seed xp can
  refine ⟨R,u,pos,r,_,t, ?_,?_⟩
  · rw [← (len A).iso e]
    exact Twin.full_move _ _ h
  · rw [← (len A).iso e, ← c]
    exact g.along _

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
