module

public import OAI.NumberTheory.Langlands.Recording.Shear
public import OAI.NumberTheory.Langlands.Recording.Both
public import OAI.NumberTheory.Langlands.Recording.RoomParity
import OAI.NumberTheory.Langlands.Recording.Layers.Valid.LayersRows
import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Cheap local parities via a binary test

The parity code on Bool tests false, never true. Thus for left/right
codes the joint parity sign operator is

`1 - f + l * r * f`

in terms of false-layer projector f, sign masks l,r.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.CheapBinary

open CategoryTheory.Langlands

open scoped Ac

def code : Set (Bool → Bool) := {g | g true = false}

lemma isCode : IsCode code where
  zero := rfl
  xor_mem g hg h hh := by simp [code] at *; simp [hg,hh]
  sep x y h := by simpa using h Bool.not rfl

variable {C : Ac.{0}} [Tensor C]

def flip (X : C) (b : Bool) : Mor X X := if b then -aid X else aid X

lemma product (X Y : C) (a b : Bool) :
    flip X a ▷ₐ Y ≫ₐ X ◁ₐ flip Y b = flip (X ⊗ₒ Y) (a ^^ b) := by
  cases a <;> cases b <;> simp [flip, neg_tMap, tMap_neg]

variable [Abel C]

omit [Tensor C] in
lemma sign {X : C} {P : Layers X Bool} (e : P.Basis) (f : Mor X X)
    (hf : f ≫ₐ e.row false = e.row false ∧ f ≫ₐ e.row true = 0)
    (g : Bool → Bool) (hg : g true = false) :
    e.sign g = aid _ + -f + flip X (g false) ≫ₐ f := by
  rw [← e.iso.hom_monic.cancel]
  apply bipro.ext_in
  intro b
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Layers.Basis.row]
  simp only [Mor.seq_assoc, Mor.add_seq, Mor.neg_seq]
  cases b <;> simp only [hf]
  · cases h : g false <;>
      exact Mor.ext fun x => by simp [e.row_sign, flip, h]
  · exact Mor.ext fun x => by simp [e.row_sign, hg]

open Room

variable [Measured C] [TensorMeasured C] [QLinear C] [Flex C] [HasShear]
  {I S : Type} [Fintype I] {m : Motion I C} {L δ ε : ℝ}
  {A : Room I C} {P : A.PairLayers Bool}

lemma cheap (hm : m.Good L δ) (hd : δ ≤ ε / 1000) (he : 0 ≤ ε)
    (ha : A.Pos) (hp : ∀ i j, (P i j).Valid)
    (f : A.End) (hf : A.Projects f (fun i j => ((P i j).inc false).range))
    (hc : m.shear A f ≤ ε / 1000)
    (p : S → Equiv.Perm I) : Cheap P p (Both.label p) m ε := by
  choose e he' using fun i j => (hp i j).basis_of_binary
    ((hp i j).nonempty_basis_of_split Flex.retract).some (f i j)
    (congrFun (congrFun hf.1 i) j) (hf.2 i j)
  have H := IsCode.pi (fun _ : I => isCode)
  refine ⟨e,_,(H.pair H).pull (Both.equiv I).injective,?_⟩
  rintro _ ⟨_,⟨_,⟨l,hl,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩,rfl⟩
  let g i j b := l i b ^^ r j b
  refine ⟨g,?_,?_⟩
  · intro s w
    dsimp only [g,Both.equiv,Both.label,Both.ask,Equiv.coe_fn_mk]
    rw [parity_xor, ← parity_perm (fun j => r j (w ((p s).symm j))) (p s)]
    simp
  · have rules := HasShear.rules hm A ha
    apply (rules.involution _ (funext fun i => funext fun j => signs_sq e g i j)).trans
    let u := A.ofLeft fun i => flip _ (l i false)
    let v := A.ofRight fun j => flip _ (r j false)
    let id' := A.ofLeft fun _ => aid _
    have : signs e g = id' + -f + A.thenDo (A.thenDo u v) f := by
      funext i j
      refine (sign (e i j) _ (he' i j) (g i j)
        (by dsimp [g]; rw [hl i, hr j]; rfl)).trans ?_
      dsimp [id', ofLeft, ofRight, u, v, thenDo]
      rw [product,tMap_aid]
    rw [this]
    have hi : m.shear A id' = 0 := rules.left _
    have hu : m.shear A u = 0 := rules.left _
    have hv : m.shear A v ≤ δ := hm.bit A _ ha
    linarith [rules.add (id' + -f) (A.thenDo (A.thenDo u v) f),
      rules.add id' (-f), rules.neg f, rules.thenDo (A.thenDo u v) f, rules.thenDo u v]

public theorem boost {L ε : ℝ} (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ η > 0, ∀ N : ℕ, ∃ δ > 0,
      ∀ {I S : Type} [Fintype I] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
        [TensorMeasured C] [QLinear C] [Flex C]
        {A : Room I C} {P : A.PairLayers Bool} (p : S → Equiv.Perm I),
        A.Pos → (∀ i j, (P i j).Valid) →
        A.Test (fun i j => ((P i j).inc false).range) η N →
        ∀ m : Motion I C, m.Good L δ →
          ∃ b : A.Boost, b.extra.Pos ∧ Cheap (b.pairs P) p (Both.label p) m ε := by
  obtain ⟨η,hη,h⟩ := HasShear.projection L (ε / 1000) hL (by positivity)
  refine ⟨η,hη,?_⟩
  intro N
  obtain ⟨δ,hδ,hd⟩ := h N
  refine ⟨min δ (ε / 1000),by positivity,?_⟩
  intro I S _ C _ _ _ _ _ _ A P p ha hp ht m hm
  have hm' : m.Good L δ :=
    {hm with bit := fun A f ha => (hm.bit A f ha).trans (min_le_left ..)}
  obtain ⟨b,f,hb,hc,hf⟩ := hd hm' ha ht
  refine ⟨b,hb,cheap hm (min_le_right ..) he.le ?_ ?_ f ⟨hf.1,?_⟩ hc p⟩
  · constructor
    · intro i
      rw [(len C).iso (b.left i),len_tObj]
      exact mul_pos (ha.1 _) (hb.1 _)
    · intro j
      rw [(len C).iso (b.right j),len_tObj]
      exact mul_pos (ha.2 _) (hb.2 _)
  · intro i j
    exact (Layers.link_move _ (b.pairIso i j).symm).valid ((hp i j).map (tRight_exact _))
  · intro i j
    rw [hf.2]
    let f₀ := (P i j).inc false
    let G := tRight (b.extra.pair i j)
    change (G.map f₀.range.incl ≫ₐ (b.pairIso i j).inv).range =
      (G.map f₀ ≫ₐ (b.pairIso i j).inv).range
    have hG : G.Exact := tRight_exact _
    rw [Mor.range_seq, Mor.range_seq, ← hG.sub_range, ← hG.sub_range, Sb.range_incl]

end OAI.NumberTheory.Langlands.Recording.CheapBinary
