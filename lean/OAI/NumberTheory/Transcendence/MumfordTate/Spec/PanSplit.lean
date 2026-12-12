module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanTensor
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Semisimple
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-! Sums of pure variations and their Hodge-slot groups. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}

/-- Finite sums of pure variations, up to isomorphism. -/
inductive Mosaic : RSys.Pred ⊤ V.Port
  | pure {l : Type} [DecidableEq l] [Fintype l] {X : V.Pan l} {w : ℤ} :
      Pure X w → Mosaic X
  | sum {l k : Type} [DecidableEq l] [Fintype l] [DecidableEq k] [Fintype k]
      {X : V.Pan l} {Y : V.Pan k} :
      Mosaic X → Mosaic Y → Mosaic (X.sum Y)
  | empty {l : Type} [DecidableEq l] [Fintype l] [IsEmpty l] (X : V.Pan l) : Mosaic X
  | iso {l k : Type} [DecidableEq l] [Fintype l] [DecidableEq k] [Fintype k]
      {X : V.Pan l} {Y : V.Pan k} :
      Mosaic Y → X.Isomorphic Y → Mosaic X

namespace Mosaic


lemma iSum {ι : Type} [DecidableEq ι] [Fintype ι] {d : ι → FI} {T : ∀ i, V.Pan (d i)}
    (h : ∀ i, Mosaic (T i)) : Mosaic (RSys.iSum T) :=
  RSys.Pred.iSum_of_sum (by intros; apply empty) (by intros; exact sum ‹_› ‹_›)
    (fun _ _ _ _ _ _ _ e h => h.iso (RSys.isomorphic_reindex _ e).symm) h

lemma tens (h : Mosaic X) (k : Mosaic Y) : Mosaic (X.tens Y) := by
  induction h with
  | empty => exact empty _
  | sum _ _ h k =>
    refine iso ?_ (RSys.isomorphic_reindex _ (Equiv.sumProdDistrib ..))
    rw [RSys.reindex_sumProdDistrib]; exact h.sum k
  | iso _ g h => exact h.iso (g.tens (.refl _))
  | pure h =>
    induction k with
    | empty => exact empty _
    | sum _ _ h k =>
      refine iso ?_ (RSys.isomorphic_reindex _ (Equiv.prodSumDistrib ..))
      rw [RSys.reindex_prodSumDistrib]; exact h.sum k
    | iso _ g k => exact k.iso ((RSys.Isomorphic.refl _).tens g)
    | pure k => exact pure (h.tens k)

lemma dual (h : Mosaic X) : Mosaic X.dual := by
  induction h with
  | empty => exact empty _
  | sum _ _ h k => rw [RSys.dual_sum]; exact h.sum k
  | iso _ g h => exact h.iso g.dual
  | pure h => exact pure h.dual

lemma eval (h : Mosaic X) (e : TensorExpr) : Mosaic (X.eval e) := by
  induction e with
  | x => exact h
  | one => exact pure pure_unit
  | plus _ _ h k => exact sum h k
  | tens _ _ h k => exact tens h k
  | dual _ h => exact dual h


lemma prop {p : RSys.Pred ⊤ V.Port} (hc : p.TensorClosed) (h : Mosaic X)
    (hp : ∀ {n : Type} [DecidableEq n] [Fintype n] {Y : V.Pan n} {w}, Pure Y w → p Y) :
    p X := by
  induction h with
  | empty => exact hc.empty _
  | sum _ _ h k => exact hc.sum h k
  | iso _ g h => exact hc.subquotient h g.subquotient
  | pure h => exact hp h

lemma et (h : Mosaic X) : ContinuousEt X :=
  prop continuousEt_closed h (fun h => h.elim fun _ h => h.et)

lemma mhs (h : Mosaic X) {x} (γ : πpath a x) : X.IsMHS (.hod x γ) :=
  prop (RSys.tensorClosed_isMHS _ _) h (fun h => h.elim fun _ h => h.mhs ..)

end Mosaic


abbrev Route (a : DOpen f) := Σ x : DOpen f, πpath a x

variable {ι : Type} (tr : ι → Route a) (t : ι → HT)

abbrev gallery (X : V.Pan n) : RSys ⊤ ι n :=
  X.restrict ⊤ fun i => .hod _ (tr i).2 (t i)


open scoped ComplexOrder in
lemma Mosaic.split (h : Mosaic X) (ht : weilParam ∈ Set.range t) :
    (gallery tr t X).EpiSplit := by
  obtain ⟨i, hi⟩ := ht
  induction h with
  | empty =>
    intro _ _ _ _ _ hf hs
    exact (RSys.polarizable_of_isEmpty _ i (.unit ..)).split_epi hf hs
  | sum _ _ h k => exact h.sum k
  | iso _ g h => exact h.subquotient (g.subquotient.restrict le_rfl _)
  | @pure l _ _ X w h =>
    obtain ⟨B, h⟩ := h
    have hp j := h.polarization _ (tr j).2
    have p : (gallery tr t X).Polarizable i ((line w).restrict ⊤ t) := by
      refine ⟨B, ⟨(hp i).isHom.rat, (hp i).isHom.rat_dR, fun j => (hp j).isHom.comm (t j)⟩, ?_⟩
      change Matrix.PosDef (B * (X.T (.hod _ (tr i).2 (t i))).val)
      rw [hi]
      exact (hp i).posDef
    intro _ _ _ _ _ hf hs
    exact p.split_epi hf hs


lemma Mosaic.vector [Chevalley] (h : Mosaic X) (ht : weilParam ∈ Set.range t) :
    RSys.VectorChevalley (gallery tr t X).group := by
  refine RSys.vector_chevalley_of_split fun e => ?_
  rw [gallery, ← RSys.restrict_eval]
  exact (h.eval e).split tr t ht


lemma _root_.OAI.NumberTheory.Transcendence.Groups.RSys.EpiSplit.reductive [StructureTheory]
    {K : IntermediateField ℚ ℂ} {I : Type*} {Z : RSys K I n} (h : Z.EpiSplit) :
    Reductive Z.group := by
  refine Z.zClosed_group.theory.reductive_of_complement Z.definedOver_group ?_
  intro U hu hs
  obtain ⟨l, Y, i, hi, hinj, rfl⟩ := (RSys.isSub_iff_group.mpr ⟨hu, hs⟩).exists_mono
  obtain ⟨p, hp, he⟩ := h.retraction hi hinj
  refine ⟨_, LinearMap.IsProj.isCompl ?_, (RSys.isSub_iff_group.mp (hi.comp hp).ker).2⟩
  rw [mulVecLin_mul]
  refine ⟨fun _ => ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [← LinearMap.comp_apply, LinearMap.comp_assoc, ← mulVecLin_mul, he, mulVecLin_one]
  rfl



abbrev hue (X : V.Pan n) (b : Route a) := X.mt (.hod _ b.2)

lemma hue_eq (X : V.Pan n) (b : Route a) :
    hue X b = (gallery (fun _ => b) id X).group := by
  rw [hue, RSys.group_top_eq, RSys.mt_eq_zSubgroupClosureOver]
  rfl

lemma Mosaic.vector_hue [Chevalley] (h : Mosaic X) (b : Route a) :
    RSys.VectorChevalley (hue X b) := by
  rw [hue_eq]
  exact h.vector _ _ ⟨_, rfl⟩

lemma Mosaic.reductive_hue [StructureTheory] (h : Mosaic X) (b : Route a) :
    Reductive (hue X b) := by
  rw [hue_eq]
  exact (h.split (fun _ => b) id ⟨_, rfl⟩).reductive

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
