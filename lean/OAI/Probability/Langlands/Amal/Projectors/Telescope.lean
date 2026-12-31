module

public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Swap
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# From pairwise apart to joint after amplification

Given factors addressed by ports into a battery, pairwise apart,
we can see any finite subfamily in a simultaneous context after
a further amplification of our battery. Just append one factor at a time.
When appending a factor X, swap it with the copy addressed by its port;
this leaves all the other addressed factors in place, by apartness.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands
open Port
open scoped Ac

variable {A : Ac} [Tensor A]

section

variable {W D X Y : A}

/-- Append Y and swap into addressed position q. -/
private def addPort (p : Port D W) (q : Port Y W) : Port (D ⊗ₒ Y) (W ⊗ₒ Y) :=
  (p.tensor (refl Y)).trans
    (.ofIso ((q.tensor (refl Y)).insertIso (tBraid Y Y)))

private theorem addPort_right (p : Port D W) (q : Port Y W) :
    (inr D Y).trans (addPort p q) = q.trans (inl W Y) := by
  have hbr : (inr Y Y).trans (.ofIso (tBraid Y Y)) = inl Y Y := by
    rw [inr, trans_mk_ofIso, inl]
    exact congrArg (mk _) (IsoA.ext (tSymmetry ..))
  rw [addPort, ← trans_assoc, inr_trans_tensor, ← inr_trans_tensor q, trans_assoc,
    ← ofIso_trans_port, ← trans_assoc, hbr, inl_trans_tensor]

private theorem addPort_apart {p : Port X W} {q : Port Y W} (h : p.Apart q) :
    (inl X Y).trans (addPort p q) = p.trans (inl W Y) := by
  obtain ⟨r,rfl,rfl⟩ := h
  suffices he : r.trans (inl W Y) = addPort ((inl _ _).trans r) ((inr _ _).trans r) by
    rw [trans_assoc, he]
  rw [← inl_trans_tensor r (refl Y), ← swap X Y, trans_assoc, ofIso_trans_port,
    ← trans_assoc, ← insertIso_trans, tensor_trans_tensor, tensor_trans_tensor, refl_trans]
  rfl

private theorem addPort_left (a : Port X D) {p : Port D W} {q : Port Y W}
    (h : (a.trans p).Apart q) :
    (a.trans (inl D Y)).trans (addPort p q) = (a.trans p).trans (inl W Y) := by
  rw [← addPort_apart h, ← inl_trans_tensor a (refl Y), addPort,
    trans_assoc, ← trans_assoc (tensor ..), tensor_trans_tensor, refl_trans]
  rfl

end

open Ctx

variable [Abel A] [Measured A] [TensorMeasured A] {B I : Type} {W : A} {F : B → A}

/-- Fit requested addresses s into a context, and this context into
a further amplification of W, with the expected port restrictions. -/
public theorem telescope (p : ∀ b, I → Port (F b) W)
    (hw : len A W = 1) (hf : ∀ b, len A (F b) = 1)
    (hp : ∀ b i c j, (b,i) ≠ (c,j) → (p b i).Apart (p c j))
    (s : Finset (B × I)) :
    ∃ (u : Ctx B) (x : u.pos → I) (V : A) (q : Port (u.eval F) V) (d : Port W V),
      len A V = 1 ∧ len A (u.eval F) = 1 ∧
      Function.Injective (fun k => (u.lab k, x k)) ∧
      (∀ k, (u.lab k, x k) ∈ s) ∧
      (∀ b i, (b,i) ∈ s → ∃ e : (leaf b).Emb u, x (e ()) = i ∧
        (e.port F).trans q = (p b i).trans d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨.one, fun k => Empty.elim k, W, mk W (tLUnit W), refl W,
      hw, len_tUnit _, fun k => Empty.elim k, fun k => Empty.elim k, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b,i⟩ := a
    obtain ⟨u,x,V,q,d,hv,hu,hx,hk,f⟩ := ih
    refine ⟨u.pair (.leaf b), Sum.elim x (fun _ => i), V ⊗ₒ F b,
      addPort q ((p b i).trans d), d.trans (inl _ _),
      by rw [len_tObj,hv,hf,one_mul], ?_, ?_, ?_, ?_⟩
    · change len A (u.eval F ⊗ₒ F b) = 1
      rw [len_tObj,hu,hf,one_mul]
    · have hne (k) : (u.lab k, x k) ≠ (b,i) :=
        fun h => ha (h ▸ hk k)
      rintro (k|_) (l|_) he
      · exact congrArg Sum.inl (hx he)
      · exact (hne k he).elim
      · exact (hne l he.symm).elim
      · rfl
    · rintro (k|_)
      · exact Finset.mem_insert_of_mem (hk k)
      · exact Finset.mem_insert_self _ _
    · intro c j hm
      rcases Finset.mem_insert.mp hm with he|he
      · cases he
        refine ⟨.inr .., rfl, ?_⟩
        rw [Emb.port_inr, addPort_right, trans_assoc]
      · obtain ⟨e,r,h⟩ := f _ _ he
        refine ⟨e.trans (.inl ..), r, ?_⟩
        rw [Emb.port_trans, Emb.port_inl, addPort_left, h, trans_assoc]
        rw [h]
        exact (hp _ _ _ _ (fun heq => ha (heq ▸ he))).post d

end OAI.Probability.Langlands.Amal.Projectors
