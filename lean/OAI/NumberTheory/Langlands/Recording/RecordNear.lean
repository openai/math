module

public import OAI.NumberTheory.Langlands.Recording.Record.RecordBasis
public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
public import OAI.NumberTheory.Langlands.CylinderScore
import OAI.NumberTheory.Langlands.SplitDirect
public import OAI.NumberTheory.Langlands.Reread
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Recording.MatchCost

/-! Cheap parities: the record grade is near the original. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]

lemma Layers.Basis.score_eq_head {L : Type} [Finite L] (o : LinearOrder L) {X : C}
    {P : Layers X L} (e : P.Basis) (F : Score (Sb X)) (l : L) :
    P.score l F = (e.iso.score F).head o l := by
  apply Score.ext
  funext t
  rw [e.valid.ge_score, Score.ge_head, IsoA.ge_score]
  ext y
  rw [e.mem_cut, Sb.mem_head]
  simp only [row, Mor.seq_apply]
  constructor
  · rintro ⟨x,hx,rfl,h⟩
    exact ⟨_,⟨x,hx,rfl⟩,h,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,h,rfl⟩
    exact ⟨x,hx,rfl,h⟩

variable [QLinear C]

lemma IsCode.nd2_reread {S : Type} [Finite S] {H : Set (S → Bool)} (h : IsCode H)
    {X : S → C} {F : Score (Sb (bipro X))} (hf : F.L2)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hc : ∀ g ∈ H, F.nd2 ((bipro.signFlip X g).score F) ≤ δ) (o : LinearOrder S) :
    F.nd2 (F.reread o) ≤ 2 * δ := by
  obtain ⟨G,hg,hc',eq⟩ := bipro.exists_split_direct F H hd hf h.xor_mem hc h.sep
  rw [two_mul]
  refine (Score.nd2_triangle hf hg (hf.reread o)).trans (add_le_add hc' ?_)
  rw [← show G.reread o = G from eq o, Score.nd2_comm]
  exact (Score.nd2_reread_le hf hg o).trans hc'

namespace Record

variable [Tensor C] [TensorMeasured C] {I S L R : Type}
  [Fintype I] [Finite S] [Finite L] [LinearOrder L] [Finite R] [LinearOrder R]
  {X : S → C} {p : S → Equiv.Perm I} {A : Room I C} {P : A.PairLayers L}
  {r : Label S I L R} {F : Score (Sb (bipro X))}

lemma near {d ε : ℝ}
    (hf : F.L2) (hr : Ordered r) (hd : 0 < d) (he : 0 ≤ ε)
    (hc : Room.Cheap P p r ((matchMotion p F).divide d) ε) :
    (∀ z, (grade p P r F z).L2) ∧
      ∃ e : Room.Splitting P, ((coords X p r e).score (F.cylinder A.slot)).nd2
        (Score.direct (grade p P r F)) ≤ 2 * ε * d := by
  obtain ⟨e,H,hH,h⟩ := hc
  let G := (coords X p r e).score (F.cylinder A.slot)
  have hg : G.L2 := (IsoA.l2_score_iff ..).mpr (hf.cylinder _)
  have eq : grade p P r F = G.head inferInstance :=
    funext fun z => (basis X p hr e).score_eq_head _ (propagate A F) z
  refine ⟨by rw [eq]; exact hg.head _, e, ?_⟩
  rw [eq, mul_assoc]
  apply hH.nd2_reread hg (mul_nonneg he hd.le)
  intro g hg'
  obtain ⟨b,hb,hc⟩ := h g hg'
  have ha : A.Auto (Room.signs e b) := fun i j =>
    ⟨_,Room.signs_sq e b i j,Room.signs_sq e b i j⟩
  change (matchMotion p F).cost _ _ / d ≤ _ at hc
  rw [div_le_iff₀ hd, matchMotion.cost_eq _ _ ha,
    IsoA.cost_square _ _ _ _ _ _ (coords_signs X p e g b hb)] at hc
  exact hc

end Record
end OAI.NumberTheory.Langlands.Recording
