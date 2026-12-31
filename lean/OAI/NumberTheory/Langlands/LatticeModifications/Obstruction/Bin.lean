module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Receipt
public import OAI.NumberTheory.Langlands.Recording.RevealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Work

/-!
# Bins of a sector partition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac
open Recording bipro
variable {S H : Type} [Finite S]

section

variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [Finite H]

lemma join_charge (k : Reveal S H) (X : S → D) (w : H → ℝ) :
    (k.joinIso X).symm.score (Score.charge X (w ∘ k.key)) = Score.charge (k.groups X) w := by
  ext t z
  rw [IsoA.ge_score, IsoA.mem_sub, Score.ge_charge, Score.ge_charge, Sb.mem_face,Sb.mem_face]
  have e (j) (s : k.fiber j) :
      proj X s ((k.joinIso X).symm.inv z) =
      proj (k.restrict X j) s (proj (k.groups X) j z) := by
    change proj X s ((k.joinIso X).hom z) = _
    rw [← Mor.seq_apply,k.join_hom_proj,Mor.seq_apply]
  constructor
  · intro h j hj
    refine el_ext (fun s => ?_)
    rw [← e]
    have l : s.val ∉ {s | t ≤ (w ∘ k.key) s} := by
      simpa [s.property] using hj
    rw [h _ l]
    simp
  · intro h s hs
    erw [e (k.key s) ⟨s,rfl⟩, h _ hs]
    simp

end

namespace Block

open CategoryTheory.Langlands

variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    {W : Backstage C M} {f : TFun C D} {I : Type}

/-- Block sum over a single bin. -/
abbrev bin (k : Reveal S H) (X : S → Block W f I) (j : H) :=
  sum (fun s : k.fiber j => X s)

@[instance_reducible]
def bins [Finite H] (k : Reveal S H) (X : S → Block W f I) :
    (sum (bin k X)).Wire (sum X) (.refl I) where
  raw := k.joinIso (fun s => (X s).raw)
  out := k.joinIso (fun s => (X s).out)
  has i := k.has_join _ (fun s => (X s).lift i)
  ok := by
    apply Stage.lifts_of_proj
    suffices ∀ j (s : k.fiber j),
        (sum (bin k X)).frame.Lifts (X s).frame
          ((k.joinIso (fun s => (X s).raw)).hom ≫ₐ proj _ s.val)
          ((k.joinIso (fun s => (X s).out)).hom ≫ₐ proj _ s.val)
      from fun s => this (k.key s) ⟨s,rfl⟩
    intro j s
    rw [k.join_hom_proj,k.join_hom_proj]
    exact (Stage.lifts_proj (fun i => (bin k X i).toStage) j).seq
      (Stage.lifts_proj (fun z : k.fiber j => (X z).toStage) s)

variable [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    [TensorExact C] [TensorMeasured D]
    {J L : Type} [Fintype J] [Fintype I] {B : Book M J L} {q : Params}

omit [TensorExact C] [TensorMeasured D] [LengthComplete D] [Fintype I] in
lemma Works.bin (r : Regime W f B q) {X : S → Block W f I}
    (h : ∀ s, (X s).Works B q) (k : Reveal S H) (j) :
    (bin k X j).Works B q :=
  Works.sum r fun s => h s

variable [Fintype H]

lemma note_reveal {X : S → Block W f I}
    (r : Regime W f B q) (h : ∀ s, (X s).Works B q)
    {F : Score (Sb (bipro fun s => (X s).out))} (hf : F.Bounded)
    (k : Reveal S H) (y : H → ℝ) (hy : letI := k.order; Antitone y)
    {a : ℝ} {err : H → ℝ} {z : I → Dial L} {x} (hx : InCube x) {c : Cell f}
    (fare : ∀ j, ((bin k X j).feed c).Fare (B.resting q) (B.rates q z x) q.R
        (c.send (k.read F j)) (a * y j) (err j)) :
    (sum X).Note c (B.resting q) (B.rates q z x) q.R
      F (Score.charge _ (y ∘ k.key)) (k.step F) a
      (∑ j, shares (bin k X) j * err j) := by
  have b : (k.step F).Bounded := by
    obtain ⟨_,_,w⟩ := hf.exists_inRange
    exact (Reveal.path_inRange w [k]).bounded
  have hw := Works.sum r h
  refine note_wire (bins k X).symm hw.rest (hw.spin z hx) b ?_
  have qa : (bins k X).symm.out.score (Score.charge _ (y ∘ k.key)) =
      Score.charge (fun j => (bin k X j).out) y := join_charge k (fun s => (X s).out) y
  have ga : (bins k X).symm.out.score (k.step F) =
      Score.direct (k.read F) := (k.joinIso _).symm_score_score _
  rw [qa,ga]
  have hw' := Works.bin r h k
  have w := Works.sum r hw'
  exact note_grade w.rest (fun j => (hw' j).rest) (w.spin z hx)
    (fun j => (hw' j).spin z hx)
    (hf.mapScore (bins k X).symm.out.rankHom) k.order hy c fare

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
