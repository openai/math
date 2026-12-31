module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.AddRow
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Discrete

/-! Expansion and the one-step identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

variable {σ τ' : Type} {r : Rows n ι τ} {p N : κ → ℕ}

open Discrete

lemma tick_equiv (p : κ → ℕ) (j : κ) :
    ∃ e : (Copies p ⊕ Unit) ≃ Copies (tick p j),
      (∀ i, (e (.inl i)).1 = i.1) ∧ (e (.inr ())).1 = j := by
  classical
  let f : Copies p → Copies (tick p j) :=
    fun i => ⟨i.1, ⟨i.2.val,i.2.isLt.trans_le (by rw [tick_apply]; omega)⟩⟩
  let g : Unit → Copies (tick p j) :=
    fun _ => ⟨j, ⟨p j, by simp [tick_apply]⟩⟩
  have h : ∀ i u, f i ≠ g u := by
    rintro ⟨i,k⟩ u e
    have he : i=j := congrArg Sigma.fst e
    subst i
    exact k.isLt.ne (congrArg (fun x => x.2.val) e)
  refine ⟨Equiv.ofBijective (Sum.elim f g) ⟨?_,?_⟩, fun _ => rfl, rfl⟩
  · rintro (⟨i,k⟩|u) (⟨i',k'⟩|u') e
    · have he : i=i' := congrArg Sigma.fst e
      subst i'
      have hk : k=k' := Fin.ext (congrArg (fun x => x.2.val) e)
      rw [hk]
    · exact (h _ () e).elim
    · exact (h _ () e.symm).elim
    · rfl
  · rintro ⟨i,⟨k,hk⟩⟩
    have hk' := hk
    rw [tick_apply] at hk'
    by_cases hki : k < p i
    · exact ⟨.inl ⟨i,⟨k,hki⟩⟩,rfl⟩
    · split at hk'
      · subst i
        have : k = p j := by omega
        subst k
        exact ⟨.inr (),rfl⟩
      · omega

namespace Rows

def run (r : Rows n ι τ) (N p : κ → ℕ) := r.join (many N p)

lemma Ok.run (h : Ok A r) (N p : κ → ℕ) : Ok A (r.run N p) := by
  rintro (i|i)
  · exact ⟨(h i).mem,(h i).norm,(h i).nonneg⟩
  · exact Ticket.ok_basic ..

lemma Bound.run [Fintype τ] [Fintype κ] {C} (h : Bound A r C)
    (hp : p ≤ N) : Bound A (r.run N p) (C + Fintype.card κ) :=
  h.join (bound_many A hp)

end Rows

def Volume.run (V : Volume n) (a : ℝ) (r : Rows n ι τ) (N : κ → ℕ)
    (H : Sq n (ι ⊕ κ)) (p : κ → ℕ) :=
  V.v ((r.run N p).mat a H)

def Laws.probe (L : Laws A a V) (r : Rows n ι τ) (N p : κ → ℕ)
    (H : Sq n (ι ⊕ κ)) (j : κ) :=
  turn ((r.run N p).push (column H (.inr j))) (L.U (N j))

namespace Laws
variable (L : Laws A a V) {H : Sq n (ι ⊕ κ)}

lemma column_probe (hr : Rows.Ok A r) (N p) (h : Herm A H) (j) :
    Column A (L.probe r N p H j) :=
  ((hr.run N p).push (h.column _)).turn (L.U_mem _)

lemma probe_step (r : Rows n ι τ) (N p : κ → ℕ) (H) (j : κ) (s : ℝ) :
    (r.run N p).mat a H + s • sqr (L.probe r N p H j) =
      (r.run N p).mat a (H + s • sqr (column H (.inr j))) := by
  rw [Rows.mat_step, probe, sqr_turn]

variable [Fintype τ] [Fintype κ]

lemma difference_run (hr : Rows.Ok A r) (h : Herm A H) (p) (j : κ) (hj : 0 < N j) :
    difference (V.run a r N H) N p j =
      width a H (.inr j) * V.run a r N H p -
        V.loss a ((r.run N p).mat a H) (L.probe r N p H j) (width a H (.inr j) + N j) := by
  obtain ⟨e,he,he'⟩ := tick_equiv p j
  let e' := (Equiv.sumAssoc τ (Copies p) Unit).trans
    (Equiv.sumCongr (Equiv.refl _) e)
  let t : Ticket n (ι ⊕ κ) := .basic (.inr j) (Real.sqrt (N j))⁻¹ 1
  have hm : V.v (((r.run N p).more t).mat a H) = V.run a r N H (tick p j) := by
    refine L.perm_rows (hr.run _ _) h e' ?_
    rintro ((i|i)|u)
    · rfl
    · exact congrArg (fun k => Ticket.basic (.inr k : ι ⊕ κ) (Real.sqrt (N k))⁻¹ 1) (he i)
    · exact congrArg (fun k => Ticket.basic (.inr k : ι ⊕ κ) (Real.sqrt (N k))⁻¹ 1) he'
  rw [difference, ← hm, mul_sub, L.more_scale (hr.run _ _) h _ (by positivity),
    L.more_special (hr.run _ _) h, mul_one]
  unfold probe Volume.run Volume.loss
  ring

include L

lemma run_zero (hr : Rows.Ok A r) (N : κ → ℕ) (h : Herm A H) :
    V.run a r N H 0 = V.v (r.mat a (H.submatrix Sum.inl Sum.inl)) := by
  symm
  have : IsEmpty (Copies (0 : κ → ℕ)) := ⟨fun x => Fin.elim0 x.2⟩
  exact L.reindex_rows (hr.run N 0) h (Equiv.sumEmpty _ _).symm Sum.inl (fun _ => rfl)

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
