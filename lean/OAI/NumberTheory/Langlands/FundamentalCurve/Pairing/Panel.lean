module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

/-!
# Tube chart data

A panel is an ordinary (full chart) or clustered tube test, as far as
concerns restrictions and readings. Its ring is a quotient of the chart.
Evaluation at matched tuples still makes sense on this quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory

variable {k : Type} [Field k] {n n' : ℕ}

/-- Panel over a bunch. -/
structure Panel (K : Kit k) (b : Bunch K.G.Z n) (B : CommAlgCat.{0} k) where
  cut : K.A b ⟶ B
  surjective : Function.Surjective cut
  eval : K.Pose n → (B →ₐ[k] K.R)
  eval_cut (p x) : eval p (cut x) = K.eval b p x

/-- The chart itself. -/
def Kit.full (K : Kit k) (b : Bunch K.G.Z n) : Panel K b (K.A b) where
  cut := 𝟙 _
  surjective := Function.surjective_id
  eval := K.eval b
  eval_cut _ _ := rfl

namespace Panel

variable {K L : Kit k} {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}
  {B C : CommAlgCat.{0} k}
variable (F : Panel K b B)

/-- Substitution compatibility. -/
def Maps (G : Panel L c C) (r : Shift K L b c) (g : B ⟶ C) : Prop :=
  F.cut ≫ g = r.f ≫ G.cut

section
variable {F} {G : Panel L c C} {r : Shift K L b c} {g : B ⟶ C}

theorem Maps.map_cut (h : F.Maps G r g) (x) : g (F.cut x) = G.cut (r.f x) :=
  congrArg (fun f : K.A b ⟶ C => f x) h

theorem Maps.eval (h : F.Maps G r g) (p x) :
    G.eval p (g x) = r.wire (F.eval (r.act p) x) := by
  obtain ⟨x,rfl⟩ := F.surjective x
  rw [h.map_cut, eval_cut, eval_cut, r.eval]
end

theorem maps_full (r : Shift K L b c) : (K.full b).Maps (L.full c) r r.f := rfl

theorem maps_from_full (G : Panel L c C) (r : Shift K L b c) :
    (K.full b).Maps G r (r.f ≫ G.cut) := rfl

/-- Reading across a sequence of matched tuples. -/
def reading (p : ℕ → K.Pose n) : Reading k K.R B where
  eval i := F.eval (p i)
  weight i := K.weight (p i)

theorem reading_cut (p) : (F.reading p).comp F.cut.hom = K.reading b p :=
  Reading.ext rfl (funext fun _ => AlgHom.ext fun _ => eval_cut ..)

/-- Price bound before stabilization. -/
def Bound (x : B) (c : ℝ) : Prop :=
  ∀ p, K.s.height (F.eval p x) ≤ c * K.weight p

theorem bound_cut (x c) : F.Bound (F.cut x) c ↔ K.Bound b x c := by
  unfold Bound Kit.Bound
  refine forall_congr' fun p => ?_
  rw [eval_cut]

variable (v : K.Valid)
include v

theorem strict (p x) : K.s.Strict (F.eval p x) := by
  obtain ⟨x,rfl⟩ := F.surjective x
  rw [eval_cut]
  exact v.strict b p x

theorem bound (x) : ∃ C : ℝ, 0 ≤ C ∧ F.Bound x C := by
  obtain ⟨x,rfl⟩ := F.surjective x
  obtain ⟨C,hc,h⟩ := v.bound b x
  exact ⟨C,hc,(bound_cut ..).mpr h⟩

theorem ok [NeZero n] (p) : (F.reading p).OK K.meter where
  pos _ := K.weight_pos _
  rat _ x := (F.strict v _ x).rat
  bound x := by
    obtain ⟨C,-,h⟩ := F.bound v x
    exact ⟨C, fun _ => h _⟩

theorem bound_one : F.Bound 1 0 := by
  rw [← map_one F.cut.hom]
  exact (bound_cut ..).mpr (v.bound_one _)

variable {F}

omit v in
theorem Bound.mono {x c c'} (hx : F.Bound x c) (h : c ≤ c') : F.Bound x c' :=
  fun p => (hx p).trans (mul_le_mul_of_nonneg_right h (K.weight_nonneg p))

theorem Bound.mul {x x' c c'} (hx : F.Bound x c) (hx' : F.Bound x' c') :
    F.Bound (x*x') (c+c') := by
  obtain ⟨x,rfl⟩ := F.surjective x
  obtain ⟨x',rfl⟩ := F.surjective x'
  change F.Bound (F.cut.hom _ * F.cut.hom _) _
  rw [← map_mul]
  exact (bound_cut ..).mpr (v.bound_mul ((bound_cut ..).mp hx) ((bound_cut ..).mp hx'))

theorem Bound.pow {x c} (hx : F.Bound x c) (j : ℕ) :
    F.Bound (x^j) (j*c) := by
  obtain ⟨x,rfl⟩ := F.surjective x
  change F.Bound (F.cut.hom _ ^ _) _
  rw [← map_pow]
  exact (bound_cut ..).mpr (v.bound_pow ((bound_cut ..).mp hx) j)

end Panel
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
