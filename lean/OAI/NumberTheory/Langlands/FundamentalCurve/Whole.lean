module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall.Music.Performance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching

/-!
# Simultaneous reading and row invariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Via Forms Global

variable {k : Type} [Field k] [Points k]

namespace Forms.Desk

open CategoryTheory

variable (X : Desk k)

/-- Point values available physically over a single finite word.
`d` is a strict clearing unit for the subalgebra carrying this point;
strict throughout, even at deleted primes. -/
def Available (w : Finset X.pool.I) : Set X.P :=
  { y | ∃ A : Subalgebra k X.R, A ≤ X.B.word w ∧
    (∃ d : X.Rˣ,
      d.val ∈ X.B.word w ∧ d⁻¹.val ∈ X.B.word w ∧
      ∀ x ∈ A, X.strict (d.val * x)) ∧
    ∃ p, y = X.board.whole.val (Phi.map (CommAlgCat.ofHom A.val) p) }

/-- In the q-completion of word inputs on the whole spectrum. -/
def OnWord (w : Finset X.pool.I) (y : X.P) : Prop :=
  y ∈ closure (X.Available w)

section
variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]

def Held [X.Working] (s : Finset X.pool.I) (y : X.P) : Prop :=
  y ∈ X.room.D ∧
    ∀ p : X.B.Rows, (∀ i ∈ s, p i = i) → (X.move p).travel y = y
end

/-- The merging property for held physical inputs. -/
def HoldsWords (k : Type) [Field k] [Points k] [HaveOmega k]
    [RatPSD.StepAction] [Points.HeightAPI k] : Prop :=
  ∀ (X : Desk k) [X.Working], X.Equipped →
    ∀ {ι : Type} [Countable ι] {s} (y : ι → X.P), (∀ i, X.Held s (y i)) →
      ∃ w, s ⊆ w ∧ ∀ i, X.OnWord w (y i)

end Forms.Desk

namespace Standard.Canvas.Hall.Music

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape CategoryTheory

private theorem combine_aux {I J K : Type} {a : I → K} {b : J → K} (p q : Place a b)
    (i j : Place b b) (h : ∀ x y, i x ≠ j y) :
    ∃ r : Place b b, ∀ x, r (p x) = i (q x) := by
  let e := Equiv.ofInjective p p.injective
  let t : Place (fun x : Set.range p => b x) b :=
    ⟨e.symm.toEmbedding.trans (i.comp q).emb, fun x => by
      obtain ⟨x,rfl⟩ := e.surjective x
      change b (i (q (e.symm (e x)))) = b (p x)
      rw [Equiv.symm_apply_apply, i.label, q.label, p.label]⟩
  obtain ⟨r,g,_⟩ := Place.extend_of_disjoint t j fun _ _ => h _ _
  exact ⟨r, fun x => (g (e x)).trans (congrArg (fun u => i (q u)) (e.symm_apply_apply x))⟩

variable {C : Canvas k} {D : C.Hall}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {M : D.Music H} {b : C.Baton}
  (h : M.Performance b)
variable {S : Cof} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : C.Role (right S) ι)

namespace Performance
include h

theorem extract_after (p : C.Plan (C.lane S)) (i : C.Rows (mid S)) x :
    M.extract b ρ (C.system.composePlan (Category.id_comp _) (C.now i) p) x =
    M.extract b ρ p x := by
  unfold extract
  rw [ContinuousLinearMap.comp_apply, h.active.cross_comp, h.active.cross_bare]
  exact PiLp.ext fun _ => h.sound.row h.active ..

theorem extract_eq (p q : C.Plan (C.lane S)) x :
    M.extract b ρ p x = M.extract b ρ q x := by
  obtain ⟨i,j,e⟩ := (C.stage (mid S)).disjoint_columns
  obtain ⟨r,t⟩ := combine_aux p q i j e
  have c : C.system.composePlan (Category.id_comp _) (C.now r) p =
      C.system.composePlan (Category.id_comp _) (C.now i) q := Place.ext t
  rw [← h.extract_after ρ p r, c, h.extract_after]

variable [CompleteSpace H] [Recovery]

/-- For one tensor, a definite representative, held when fixing the anchor. -/
theorem represents_held (y : M.target ρ) :
    ∃ T : Col ι (D.X (right S)).P, ‖T‖ = ‖y‖ ∧ (∀ p, M.extract b ρ p T = y.val) ∧
      (∀ j, T j ∈ (D.X (right S)).D) ∧
      ∀ i : C.Rows (right S), i (b.anchor S).i = (b.anchor S).i →
        ∀ j, (D.row i).travel (T j) = T j := by
  obtain ⟨p,r⟩ := C.ramp_exists S
  have g := h.recovery ρ r
  let T := (h.theta ρ r).adjoint y
  have inv := g.inverse y
  have n : ‖T‖ = ‖y‖ := norm_adjoint_iso _ _ inv
  obtain ⟨_,d⟩ := g.log y
  refine ⟨T,n,fun _ => (h.extract_eq ρ _ p T).trans (congrArg Subtype.val inv),
    fun j => (d j).choose, fun i hi j => ?_⟩
  have one : rowGauge b ρ i = 1 := b.wear_one ρ (b.val_id _ hi)
  have fixed : twist D.row (rowGauge b ρ) i T = T :=
    adjoint_eq_of_norm _ g.inverse _ _ ((h.theta_row ..).trans inv)
      (by rw [LinearIsometry.norm_map,n])
  rw [twist_apply,one,Submonoid.coe_one,mv₂_one] at fixed
  exact congrArg (fun x => x j) fixed

end Performance
end Standard.Canvas.Hall.Music
end OAI.NumberTheory.Langlands.FundamentalCurve
