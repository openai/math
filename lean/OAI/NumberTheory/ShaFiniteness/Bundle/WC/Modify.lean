module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-! Changing lattices. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


section
variable (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)

omit [W.Sound] in
theorem deg_modify (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v)) := by
  have hf (M N : A.Bases) (e : ∀ᶠ v in cofinite, M v = N v) :
      Function.HasFiniteSupport (fun v => wt v * (A.red v X).idx (M v) (N v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      e.mono (fun v t => by rw [t,Tower.Sub.idx_self,mul_zero])
  rw [deg,deg,add_assoc,←WithBot.coe_add,
    ← finsum_add_distrib (hf _ _ A.coat.near) (hf _ _ h)]
  refine congrArg (_ + ·) (congrArg _ (finsum_congr fun v => ?_))
  rw [← mul_add, add_comm, Tower.Sub.idx_add]
  rfl

theorem mass_modify :
    (A.modify L h).mass =
      A.mass + ∑ᶠ v, wt v * (L v).idx (A.base v) := by
  apply price_eq
  rw [deg_modify,deg_top,WithBot.coe_add]
  simp only [red_top, Tower.Sub.idx_top]


omit [W.Sound] in
theorem deg_modify_sum (s : Finset V) (hs : ∀ v ∉ s, L v = A.base v) (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ v ∈ s, wt v * (A.red v X).idx (L v) (A.base v)) := by
  rw [deg_modify,finsum_eq_sum_of_support_subset _ (s:=s)]
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hn
  rw [hs v hn,Tower.Sub.idx_self,mul_zero] at hv
  contradiction

theorem mass_modify_sum (s : Finset V) (hs : ∀ v ∉ s, L v = A.base v) :
    (A.modify L h).mass =
      A.mass + ∑ v ∈ s, wt v * (L v).idx (A.base v) := by
  apply price_eq
  rw [deg_modify_sum _ _ _ s hs,deg_top,WithBot.coe_add]
  simp only [red_top,Tower.Sub.idx_top]

end

section
variable {A B} (L : A.Bases) (K : B.Bases)
  (h : ∀ᶠ v in cofinite, L v = A.base v)
  (i : ∀ᶠ v in cofinite, K v = B.base v)
  {f : A.obj ⟶ₒ B.obj} {k : ℝ}

omit [W.Sound] in
theorem Spec.modify {v g} (q : A.Spec B f v g) (hg : g.Sends (L v) (K v)) :
    (A.modify L h).Spec (B.modify K i) f v g := ⟨q.sync,hg⟩


theorem fee_modify_iff
    (q : ∀ v, (L v = A.base v ∧ K v = B.base v) ∨
      ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k ↔ A.Fee B f k := by
  let P : (A.prod B).Bases := fun v => (L v).prod (K v)
  have p : ∀ᶠ v in cofinite, P v = (A.prod B).base v :=
    (h.and i).mono fun _ hv => congrArg₂ Tower.Lat.prod hv.1 hv.2
  have e (v) :
      ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v) =
        (A.red v ⊤).idx (L v) (A.base v) := by
    rcases q v with ⟨u,t⟩ | ⟨g,s,sg⟩
    · unfold P
      rw [u,t,Tower.Sub.idx_self]
      exact Tower.Sub.idx_self ..
    · rw [s.sync.graph,red_top,Tower.Sub.idx_top]
      exact Tower.Hom.idx_graph sg s.sends
  rw [Fee,deg_modify]
  change (_ ≤ ((A.prod B).modify P p).deg f.graph + _) ↔ _
  rw [deg_modify]
  simp only [e]
  rw [add_right_comm _ _ (k : WithBot ℝ), WithBot.add_le_add_iff_right WithBot.coe_ne_bot]
  rfl


theorem Fee.modify (hf : A.Fee B f k)
    (q : ∀ v, ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k :=
  (fee_modify_iff L K h i (fun v => Or.inr (q v))).mpr hf

theorem Integral.modify (hf : A.Integral B f)
    (q : ∀ v, (A.hot B f v).Sends (L v) (K v)) :
    (A.modify L h).Integral (B.modify K i) f :=
  Fee.modify L K h i hf (fun v => ⟨_,hf.specialize v,q v⟩)

theorem Integral.modify_left (hf : A.Integral B f)
    (q : ∀ v, (A.hot B f v).Sends (L v) (B.base v)) :
    (A.modify L h).Integral B f :=
  hf.modify L B.base h (Eventually.of_forall fun _ => rfl) q

theorem Integral.modify_right (hf : A.Integral B f)
    (q : ∀ v, (A.hot B f v).Sends (A.base v) (K v)) :
    A.Integral (B.modify K i) f :=
  hf.modify A.base K (Eventually.of_forall fun _ => rfl) i q

end


theorem rational_modify_iff {L K h i} {f : A.obj ⟶ₒ B.obj} :
    (A.modify L h).Rational (B.modify K i) f ↔ A.Rational B f := by
  rw [rational_iff, rational_iff, good_iff, good_iff]; rfl

theorem integral_enlarge (L h) (hle : ∀ v, A.base v ≤ L v) :
    A.Integral (A.modify L h) A.obj.id :=
  A.integral_id.modify_right L h (fun v => by rw [(A.spec_id v).hot]; exact hle v)

theorem integral_shrink (L h) (hle : ∀ v, L v ≤ A.base v) :
    (A.modify L h).Integral A A.obj.id :=
  A.integral_id.modify_left L h (fun v => by rw [(A.spec_id v).hot]; exact hle v)

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
