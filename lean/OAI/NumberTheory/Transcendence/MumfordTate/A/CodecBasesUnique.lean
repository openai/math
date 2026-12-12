module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometryProof
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Generator
public import OAI.NumberTheory.Transcendence.Eff.Determinism

/-!
# Unambiguity of Cell basis codes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Module AlgebraicGeometry

attribute [local instance] Object.rep

lemma unambiguous_of_can {α : Type*} [ERep α] (f : α → Format)
    (h : Can (ALL x, (f x).task ⟶ₑ getE x))
    (d : Can (semiEqE α)) :
    Unambiguous f := by
  intro a b n ha hb
  obtain ⟨_, h⟩ := h
  obtain ⟨z,hz⟩ := exists_EArg_out (Part.some n)
  exact deterministic d (h a z ⟨n,ha,hz⟩) (h b z ⟨n,hb,hz⟩)

-- Even without knowing equality on the module:
open _root_.OAI.NumberTheory.Transcendence.Effective.Vector in
lemma semi_basis_eq :
    Can (VSR R M, VIDX ι, semiringOps R ⟶ₑ semiEqE R ⟶ₑ finData ι ⟶ₑ
      semiEqE (Basis ι R M)) := by
  eff_intro' R M ι b c
  have : b = c ↔ ∀ i, b.repr (b i) = b.repr (c i) := by
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact DFunLike.ext_iff
  rw [this]
  eff

lemma bases_unique [CellEnum] [BettiBasisAPI] [EDR]
    (K : Type) [Field K] [ERep K] [Algebra K ℂ]
    (h : Can (cellBaseData (algebraMap K ℂ))) (cf : K → Format)
    (c : Can (ALL x, codec (cf x) (getE x))) :
    BasesUnique K cf := by
  intro A i
  let := i.label.rep
  have hA := can_object h A
  have hl : Eff i.label := eff_label i.label
  have hi : Can (finData i) := by eff_apply can_label_finData i i.label; eff
  apply unambiguous_of_can
  · eff_intro r _
    eff_apply FramesEff.read
    all_goals first | eff | skip
    eff_apply decode (.bases cf A.label i.label r) <;> eff
  · eff_intro r s
    rw [Cell.Frames.ext_iff]
    eff [semi_basis_eq]

end OAI.NumberTheory.Transcendence.Effective.Codec
