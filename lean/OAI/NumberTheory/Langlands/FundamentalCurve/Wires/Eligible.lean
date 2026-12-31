module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Covariant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Higher
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Incidence

/-!
# Eligibility

Proof `fc:binary:residue` (eligibility and residue compatibility
of elementary expressions) and closure for general backgrounds.
The key step of division is checked pose-by-pose using
`Wires.DivisionOK`; residue compatibility follows merely from
uniqueness of the (rationally split or zero) quotient of tangent
arrows, without having to compare contacts at different poses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Filter Topology Function Scores Ground
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {X Y Z : W.C} {D : W.Denoms} [D.Laws]
  {d : G.Z → G.Z → Mor Y Z} {f : G.Z → G.Z → Mor X Z}
  {q : G.Z → G.Z → Mor X Y} {U F : Pattern G.Z}

namespace Denoms

export Denoms.Laws (factor cutoff pole shift flip amp iso)

theorem Has.expr (h : D.Has U d) : D.Expr d := by
  obtain ⟨_, _, _, ha, hb, e|e⟩ := D.factor h
  · rw [funext (fun x => funext (e x))]
    exact .seq (.right ha) (.left hb)
  · rw [funext (fun x => funext (e x))]
    exact .seq (.left ha) (.right hb)

theorem Has.exists_quotient (h : D.Has U d)
    (ht : G.Tests W.score.nu U f) : ∃ q, Quotient U d f q := by
  have a (x y) : ∃ q, q ≫ₐ d x y = f x y ∧ (0 < U (x / y) → q = 0) := by
    rcases (U.nonneg (x / y)).eq_or_lt with a | a
    · obtain ⟨e, he, _⟩ := D.pole h x y a.symm
      exact ⟨f x y ≫ₐ e.inv, by simp [← he], fun b => (b.ne a).elim⟩
    · exact ⟨0, by rw [Mor.zero_seq, (ht _ _).zero a], fun _ => rfl⟩
  choose q eq zero using a
  exact ⟨_, eq, zero⟩

end Denoms

namespace Quotient

theorem vanishes (h : Quotient U d f q) (hd : D.Has U d)
    {x y} (hf : f x y = 0) : q x y = 0 := by
  rcases (U.nonneg (x / y)).eq_or_lt with a|a
  · obtain ⟨e, he, _⟩ := D.pole hd x y a.symm
    have r := h.seq x y
    rw [← he, e.seq_hom_eq_iff, hf, Mor.zero_seq] at r
    exact r
  · exact h.zero _ _ a

variable [W.Laws] [G.LambdaRules]

private theorem pole_gain
    {x y} {a : Mor X Z} {b : Mor Z Y}
    (ha : W.score.Strict a) (hb : W.score.Pole U x y b)
    (out : x / y ∉ U.carrier) (h : U.Envelope F) (ht : G.TestsAt W.score.nu F x y a)
    (p : A.Pt) :
    W.score.StrictAt p b ∨ 0 < W.score.depth p (a ≫ₐ b) := by
  by_cases hp : p ∈ Set.range A.inc
  swap; · exact .inl (hb.wandering hp)
  obtain ⟨χ, rfl⟩ := hp
  by_cases hi : χ ∈ G.incidence x y U.carrier
  swap
  · left
    exact ⟨hb.rat, by simpa [D_out hi] using hb.depth χ⟩
  right
  have bnd := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (D_margin h out hi)
  apply lt_of_lt_of_le _ (W.seq.depth _ ha.rat hb.rat)
  apply lt_of_lt_of_le _ (add_le_add (ht.depth χ) (hb.depth χ))
  rw [← sub_eq_add_neg]
  exact EReal.sub_pos.mpr bnd

theorem ok (h : Quotient U d f q)
    (hd : D.Has U d) (hf : U.Envelope F) (ht : G.Tests W.score.nu F f)
    {x y} (a : W.score.Strict (f x y)) (b : W.score.Strict (d x y)) :
    W.DivisionOK (f x y) (d x y) (q x y) := by
  by_cases hx : x / y ∈ U.carrier
  · have z := h.vanishes hd ((ht x y).zero ((U.nonneg _).trans_lt (hf.margin _ hx)))
    exact W.divisionOK b (by rw [z]; exact W.score.strict_zero)
      ⟨h.seq x y, .inl z⟩ (by simp [z])
  obtain ⟨e, he, hp⟩ := D.pole hd _ _ (U.of_notMem hx)
  have eq := e.seq_hom_eq_iff.mp (he ▸ h.seq x y)
  have hr : W.score.rat (q x y) := eq ▸ W.seq.rat a.rat hp.rat
  have local_bound p : W.score.StrictAt p e.inv ∨ 0 < W.score.depth p (q x y) := by
    rw [eq]
    exact pole_gain a hp hx hf (ht _ _) p
  have hi : d x y ≫ₐ e.inv = aid _ := he ▸ e.hom_inv
  refine W.divisionOK b ⟨hr, ?_⟩ ⟨h.seq x y, .inr ⟨_, hp.rat, hi⟩⟩ ?_
  · intro p
    rcases local_bound p with hs|hs
    · rw [eq]
      exact ((a.strictAt _).seq hs).ok
    · exact hs.le
  · intro p hn
    exact ⟨_, (local_bound p).resolve_right (fun h => hn (W.score.tan_eq_zero hr h)), hi⟩

end Quotient

namespace Denoms

variable [W.Laws] [G.LambdaRules] [A.Top]

theorem Expr.compatible (h : D.Expr f) :
    W.score.Compatible (.pair G) (uncurry f) := by
  induction h with
  | left ha =>
    exact .unary ha Prod.fst (continuous_fst.tendsto _) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => And.left)
  | right ha =>
    exact .unary ha Prod.snd (continuous_snd.tendsto _) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => And.right)
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V h a => exact (W.embeds_wr V h).compatible.mpr a
  | inverse _ l r h a =>
    exact a.inverse (fun _ => l _ _) (fun _ => r _ _) (fun _ => h _ _)
  | limit _ _ h s a => exact .limit _ a h (fun _ => s _ _)
  | divide _ _ d f t q a b =>
    exact a.division b (fun p => q.ok d f t (a.strict p) (b.strict p))

theorem Expr.eligible (h : D.Expr f) : W.score.Eligible f :=
  compatible_pair.mp h.compatible

theorem Selected.eligible (h : D.Selected f) : W.score.Eligible f := by
  obtain ⟨V, p, a⟩ := h
  exact compatible_pair.mp ((W.embeds_wr V p).compatible.mp a.compatible)

variable {c : Context G.Z} {g : (Fin c.n → G.Z) → Mor X Y}

theorem Generated.covariant (h : D.Generated c g) : W.score.Covariant g := by
  apply compatible_pi.mp
  induction h with
  | binary hf i j => exact compatible_pi.mpr (hf.eligible.eval i j)
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V p a => exact (W.embeds_wr V p).compatible.mpr a
  | inverse _ l r h a => exact a.inverse l r h
  | limit _ _ h s a => exact .limit _ a h s

theorem Background.covariant (h : D.Background c g) : W.score.Covariant g :=
  h.generated.covariant

end Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
