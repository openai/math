module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.PayMotion
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Normal
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Sparse

/-!
# Exact-treated lattice sequences satisfy the flow law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve Trop Filter Topology
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {L : Type*} [Lattice L]

private lemma thin (X : System k R) :
    ∃ (f : ℕ → System k R) (r : ℕ), 0 < r ∧
      (∀ n, (f n).Spanned r) ∧ (∀ n, (f n).term = n • X.term) ∧
      (∀ n, f (n+1) ≤ X * f n) ∧ (∀ n, f n ≤ X ^ n) := by
  obtain ⟨r,h,x,e⟩ := X.exists_spanned
  let : Nonempty (Fin r) := ⟨⟨_,h⟩⟩
  have b := X.span_full e
  have : X = System.of_tuple k x b := System.sub_injective e.symm
  subst X
  refine ⟨fun n => System.of_tuple k _ (full_tuple_pow x b n), _, Fintype.card_pos,
    fun n => System.spanned_tuple .., ?_, ?_, ?_⟩
  · intro n
    rw [System.term_of_tuple, System.term_of_tuple, of_tuple_pow]
  · intro n
    rw [System.le_def, System.sub_mul]
    simp only [System.sub_of_tuple, Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [pow_succ']
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  · intro n
    rw [System.le_def, System.sub_pow]
    simp only [System.sub_of_tuple, Submodule.span_le, Set.range_subset_iff]
    exact fun i => Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self _)) n

variable (w : LatticeData k R L)

private lemma sup_deg {a b c d : L} (h : a ≤ b ∧ w.deg a = w.deg b)
    (i : c ≤ d ∧ w.deg c = w.deg d) :
    w.deg (a ⊔ c) = w.deg (b ⊔ d) := by
  apply (w.mono (sup_le_sup h.1 i.1)).antisymm
  linarith [w.modular a c, w.modular b d, w.mono (inf_le_inf h.1 i.1)]

variable [Nonempty L]

private lemma same {A B : L} {X Y : System k R}
    (h : w.Exact X A B) (xy : Y ≤ X) (e : Y.term = X.term) :
    w.act Y A ≤ B ∧ w.deg (w.act Y A) = w.deg B := by
  have a := (w.act_mono_system xy A).trans h.1
  refine ⟨a,(w.mono a).antisymm ?_⟩
  have t := w.low_le Y A
  rw [← w.alpha_term, e, h.2, LatticeData.gain] at t
  linarith

lemma lapse : Flows w := by
  intro A X Y b c eb ec
  obtain ⟨f,r,r0,hf,e,u,l⟩ := thin X
  obtain ⟨g,s,s0,hg,d,v,m⟩ := thin Y
  let z n := f n ⊔ g n
  have mul {P P' Q Q' : System k R} (h : P ≤ P') (i : Q ≤ Q') :
      P * Q ≤ P' * Q' := by
    rw [← sup_eq_right.mpr h, ← sup_eq_right.mpr i, System.sup_mul, System.mul_sup]
    exact le_sup_of_le_left le_sup_left
  have next n : z (n+1) ≤ (X ⊔ Y) * z n :=
    sup_le ((u n).trans (mul le_sup_left le_sup_left))
      ((v n).trans (mul le_sup_right le_sup_right))
  have term n : (z n).term = n • (X ⊔ Y).term := by
    unfold z
    rw [System.term_sup,e,d,System.term_sup,nsmul_sup]
  have t := (w.tendsto_gain_sparse _ z next (add_pos r0 s0)
    (fun n => (hf n).sup (hg n)) term A).sub
    (w.tendsto_gain_sparse _ g v s0 hg d A)
  rw [← w.alpha_term, ← w.alpha_term, ← map_sub, System.term_sup,
    sup_sub, sub_self] at t
  apply t.congr
  intro n
  have a := same w (eb n) (l n) ((e n).trans (System.term_pow ..).symm)
  have p := same w (ec n) (m n) ((d n).trans (System.term_pow ..).symm)
  dsimp only [z, LatticeData.gain, LatticeData.δ]
  rw [← sub_div, w.sup_act, sup_deg w a p, p.2, sup_comm (b n)]
  ring

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
