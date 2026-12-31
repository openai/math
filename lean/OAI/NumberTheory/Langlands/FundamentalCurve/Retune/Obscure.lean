module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Null

/-! Nullity as least predicate. Flatten approximation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable [Points k] {R : CommAlgCat.{0} k} {d : Deco R}

/-- A principal cover of width at most N. -/
def Cover {R : Type} [CommRing R] (N : ℕ) (P : R → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nat.card ι ≤ N ∧
    ∃ f : ι → R, Ideal.span (Set.range f) = ⊤ ∧ ∀ i, P (f i)

lemma cover_iff {R : Type} [CommRing R] {N : ℕ} {P Q : R → Prop}
    (e : ∀ r, P r ↔ Q r) : Cover N P ↔ Cover N Q := by
  rw [funext fun r => propext (e r)]

section
variable {b : Budget R} {N : ℕ} {t : ℝ}
variable (P : (r : R) → Expr (d.push (toAway R r)) → Prop)

lemma page_iff :
    (∃ p : Page d b N t, ∀ i, P _ (p.e i)) ↔
      Cover N (fun r => ∃ y, b.Tiny (toAway R r) N y t ∧ P r y) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.ι,p.finite,p.card,p.x,p.span,fun i => ⟨_,p.tiny i,h i⟩⟩
  · rintro ⟨ι,fin,c,x,s,h⟩
    choose y tiny h using h
    exact ⟨{ ι := ι, card := c, x := x, span := s, e := y, tiny := tiny }, h⟩
end

variable (k) in
abbrev Preds := ∀ R : CommAlgCat.{0} k, (d : Deco R) → Expr d → Prop

variable (P : Preds k)

def Blurry (x : Expr d) : Prop :=
  ∃ b : Budget R, b.Valid d ∧ ∃ N, ∀ n,
    Cover N fun r => ∃ y, b.Tiny (toAway R r) N y (tol n) ∧
      P _ _ (x.restrict r - y)

def Rules (d : Deco R) : Prop :=
  P R d 0 ∧
  (∀ x y, P R d x → P R d y → P R d (x+y)) ∧
  (∀ (a : Reals R) x, P R d x → P R d (a • x)) ∧
  (∀ x S (f : R ⟶ S), PositiveFree f.op →
    P S (d.push f) (Expr.map (d.hom_push _) x) → P R d x) ∧
  (∀ x, Blurry P x → P R d x)

theorem null_rules (d : Deco R) : Rules (fun _ => Null) d := by
  refine ⟨.zero d, fun _ _ => NullRel.add, fun _ _ => NullRel.smul _,
    fun _ _ _ h => NullRel.free h trivial, ?_⟩
  rintro x ⟨b,h,N,H⟩
  have z := fun n => (page_iff (fun r y => Null _ (x.restrict r - y))).mpr (H n)
  choose p pnull using z
  exact .approx h p pnull

theorem rules_of_null (h : ∀ R (d : Deco R), Rules P d)
    {x : Expr d} (p : Null d x) : P R d x := by
  induction p with
  | zero => exact (h _ _).1
  | add _ _ x y => exact (h _ _).2.1 _ _ x y
  | smul _ _ x => exact (h _ _).2.2.1 _ _ x
  | free f _ _ x => exact (h _ _).2.2.2.1 _ _ _ f x
  | @approx _ _ b N x hb pages _ z =>
    refine (h _ _).2.2.2.2 _ ⟨b,hb,N,fun n => ?_⟩
    exact (page_iff (fun r y => P _ _ (x.restrict r - y))).mp ⟨pages n,z n⟩

theorem null_iff (x : Expr d) :
    Null d x ↔ ∀ P : Preds k, (∀ R (d : Deco R), Rules P d) → P R d x :=
  ⟨fun p P h => rules_of_null P h p, fun h => h _ fun _ => null_rules⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
