module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Loci.DisjointCells
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Retained
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders

/-! # Gates defining retained loci on a unary chart -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
variable {X : Type} [TopologicalSpace X] {a U V : Pattern X}

theorem Envelope.dominate_nat (h : a.Envelope V) (hu : U.carrier ⊆ a.carrier) :
    ∃ n : ℕ, U ≤ n • V := by
  let D n := {x | U x < (n : ℕ) • V x}
  have hd (n) : IsOpen (D n) := by
    have hn : Continuous (fun x => -(n • V x)) :=
      (h.cutoff.continuous.const_smul n).neg
    simpa [D, Set.preimage, ← sub_eq_add_neg] using
      (U.upper.add hn.upperSemicontinuous).isOpen_preimage 0
  have hm : Monotone D := fun _ _ hn x hx =>
    lt_of_lt_of_le hx (nsmul_le_nsmul_left (V.nonneg x) hn)
  obtain ⟨n, hn⟩ := U.isCompact.elim_directed_cover D hd
    (fun x hx => Set.mem_iUnion.mpr (exists_lt_nsmul (h.margin.pos (hu hx)) (U x)))
    hm.directed_le
  refine ⟨n, Margin.le (fun x hx => ?_)⟩
  have he (m : ℕ) : (m • V) x = m • V x := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, add_apply, ih, ← succ_nsmul]
  rw [he]
  exact hn hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open TopologicalSpace
variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable {B : Stage m} {i : M} {s : Scores A (m i).R}

/-- Gates defining numbered loci. -/
structure OrbitGates (B : Stage m) (i : M) (s : Scores A (m i).R)
    (o : G.Retained) (r : ℕ → B.Chart) : Prop where
  radical (n) : (Ideal.span {r n}).radical = B.cell i s (o.slot n)
  pass (n) : s.Pass (.base _ (o.slot n).isCompact) (B.read i (r n))
  coprime {i j} : i ≠ j → IsCoprime (r i) (r j)

namespace Localizes

variable (l : B.Localizes i s) [G.Top] [s.Play (m i)]
include l

theorem compact_gate (C : Compacts G.Pt) (hc : IsOpen (C : Set G.Pt)) :
    ∃ x, (Ideal.span {x}).radical = B.cell i s C ∧
      s.Pass (.base _ C.isCompact) (B.read i x) := by
  let a := Pattern.base _ C.isCompact
  obtain ⟨F,U,hF,hU,x,hx⟩ := l.gate_avoid a hc (fun _ => id)
  refine ⟨x, le_antisymm (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).mpr
    (pass_mem (hx.pass hF)))) ?_, hx.pass hF⟩
  have hv : B.unaryIdeal i s a ≤ (Ideal.span {x}).radical := by
    intro y hy
    obtain ⟨V,hV,hy'⟩ := l.exists_envelope_mem hy
    obtain ⟨n,hn⟩ := hV.dominate_nat hU
    have he (j : ℕ) : y ^ j ∈ B.unaryIdeal i s (j • V) := by
      induction j with
      | zero => rw [zero_smul, unaryIdeal_zero]; trivial
      | succ j ih => rw [pow_succ, succ_nsmul]; exact l.mul_mem_unaryIdeal ih hy'
    exact ⟨n, Ideal.mem_span_singleton.mpr
      (l.dvd_of_mem hx (B.unaryIdeal_anti i s hn (he n)))⟩
  exact (Ideal.radical_mono hv).trans (Ideal.radical_idem _).le

theorem orbit_gates (hl : B.Loci i s) (o : G.Retained) :
    ∃ r, B.OrbitGates i s o r := by
  choose r hr hp using fun n => l.compact_gate _ (o.open_slot n)
  exact ⟨r, hr, hp, fun hn => hl.coprime (o.disjoint hn) (hr _).ge (hr _).ge⟩

end Localizes
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
