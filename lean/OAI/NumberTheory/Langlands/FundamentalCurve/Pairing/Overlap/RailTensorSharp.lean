module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailDiamond
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.SharpTensor
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Tensor sharpness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

variable {X Y : W.C}

lemma twice_tensor (f : IsoA X X) (g : IsoA Y Y) (n) :
    twice (f.tensor g) n = (twice f n).tensor (twice g n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [twice, ih, twice, twice, IsoA.tensor_trans]

lemma twice_refl (X : W.C) (n) : twice (IsoA.refl X) n = IsoA.refl X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twice, ih]
    exact IsoA.ext (Mor.aid_seq _)

lemma Admits.twice_mem {p : Mor X X → Prop} {f : IsoA X X} (h : Admits p f) (n) :
    p (twice f n).hom ∧ p (twice f n).inv := by
  induction n with
  | zero => exact ⟨h.hom,h.inv⟩
  | succ n ih => exact ⟨h.sq ih.1, h.sq ih.2⟩

lemma Rail.sharpTensor [W.Laws] (r : Rail W R) (ht : r.Tensorial)
    {p : Mor X X → Prop} {q : Mor Y Y → Prop}
    {f : IsoA X X} {g : IsoA Y Y}
    (hf : Admits p f) (hg : Admits q g)
    (sep : ∀ a b, p a → q b → r.Foreign a b) :
    SharpTensor f g := by
  intro d hx hy
  have aux {a b} (ha : p a) (hb : q b) : r.Covers (a ▷ₐ Y) (X ◁ₐ b) :=
    r.covers ht (hf.rat ha) (hg.rat hb) (sep _ _ ha hb)
  apply r.sharp
  · intro n
    change r.Covers (twice d.x n).hom (twice d.y n).hom
    rw [hx,hy,twice_tensor,twice_tensor,twice_refl,twice_refl]
    exact aux (hf.twice_mem n).1 (hg.twice_mem n).1
  · intro n
    change r.Covers (twice d.x n).inv (twice d.y n).inv
    rw [hx,hy,twice_tensor,twice_tensor,twice_refl,twice_refl]
    exact aux (hf.twice_mem n).2 (hg.twice_mem n).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
