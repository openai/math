module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Schur

/-! Assembly of slot data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


variable {B : Rect n ι κ} {C : Sq n κ}

lemma Herm.left (h : Herm A (MatrixVolume.attach D B C)) : Herm A D := h.submatrix Sum.inl
lemma Herm.right (h : Herm A (MatrixVolume.attach D B C)) : Herm A C := h.submatrix Sum.inr
lemma Herm.off (h : Herm A (MatrixVolume.attach D B C)) : Over A B :=
  fun i j => h.over (.inl i) (.inr j)

lemma Herm.shift [DecidableEq κ] (h : Herm A (MatrixVolume.attach D B C)) :
    Herm A (MatrixVolume.attach D B (C-1)) := h.left.attach h.off (h.right.sub Herm.one)

def attachLinear : Sq n ι × Rect n ι κ × Sq n κ →ₗ[ℝ] Sq n (ι ⊕ κ) where
  toFun t := attach t.1 t.2.1 t.2.2
  map_add' x y := by ext (i|i) (j|j) : 1 <;> simp [attach]
  map_smul' r x := by ext (i|i) (j|j) : 1 <;> simp [attach]

lemma continuous_attach : Continuous
    (fun t : Sq n ι × Rect n ι κ × Sq n κ => attach t.1 t.2.1 t.2.2) := by
  apply continuous_matrix
  rintro (i|i) (j|j) <;> simp [attach] <;> fun_prop

lemma tendsto_attach {S : Type*} {l : Filter S}
    {d b c} (hd : Tendsto d l (𝓝 D)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C)) :
    Tendsto (fun s => attach (d s) (b s) (c s)) l (𝓝 (attach D B C)) :=
  (continuous_attach.tendsto (D,B,C)).comp (hd.prodMk_nhds (hb.prodMk_nhds hc))

lemma tendsto_schur [Fintype κ] {S : Type*} {l : Filter S}
    {d b c} (hd : Tendsto d l (𝓝 D)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hp : Pos C) :
    Tendsto (fun s => schur (d s) (b s) (c s)) l (𝓝 (schur D B C)) := by
  have h : Continuous (fun t : Rect n ι κ × Sq n κ => t.1 * t.2 * t.1ᴴ) := by fun_prop
  have hg := (h.tendsto (B,inverse C)).comp
    (hb.prodMk_nhds ((continuousAt_inverse hp).tendsto.comp hc))
  exact hd.sub hg

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
