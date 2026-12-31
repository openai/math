module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip

/-!
Axle fuel at one root, indexed as in a Print.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


open Insertion

set_option backward.isDefEq.respectTransparency.types false in
inductive Kind where
 | apex
 | shallow
 | deep
 deriving DecidableEq, Fintype

/-- None for top; some for parts of the tips. -/
abbrev Snack (K : Type) := Option (K × Kind)

def tip {K V : Type*} (f : Option (K × Kind) → V) (k : K) : Tip V :=
  ⟨f (k, Kind.apex), f (k, Kind.shallow), f (k, Kind.deep)⟩

variable {K : Type}

structure Sweet (κ : ℝ) (f : Snack K → ℝ) : Prop where
  good (k) : (tip f k).Good κ
  excl {k l} : ¬(tip f k).Flat → ¬(tip f l).Flat → k = l

variable {R : Roster}

structure Serving (D : Setting R) (S : Shape R) (F : FieldOver R.toGround) (K : Type) where
  axle : Snack K → Axle D S
  price : (Scene.residual S F).Strings → D.Stone → Snack K → ℝ

def lighthouse {S : Shape R} (D : Setting R) (b : Wall.Badge S R.home) (v : ℝ) :
    Basin D S :=
  ⟨b.coast, .const 1, v / 4, Set.univ⟩

namespace Serving
variable {D : Setting R} {S : Shape R} {F : FieldOver R.toGround}
variable (g : Serving D S F K)

structure Prepared (t : unitBall F.K) (v κ r H : ℝ)
    (b : Wall.Badge S R.home) (band : Set D.Stone) : Prop where
  badge (s) : (g.axle s).b = b
  window (s) : (g.axle s).window = band
  good (s) : (g.axle s).Good
  weather (s) : (g.axle s).Weather t (v / 4) (fun x d => g.price x d s)
  sweet (x d) : Sweet (v * κ) (g.price x d)
  cap (x d k) : (tip (g.price x d) k).apex ≤ H
  well (x d k) : (tip (g.price x d) k).apex ≤
    r * (lighthouse D b v).stoneHeight x d


end Serving

variable {S : Shape R} {F : FieldOver R.toGround}

lemma le_lighthouse (D : Setting R) (b : Wall.Badge S R.home) (v : ℝ)
    (x : (Scene.residual S F).Strings) (d : D.Stone)
    (j : R.JAll) {s : ℝ} (h : s ≤ v / 4)
    (hn : Scene.CrossNear (.const s) (j • x) (b.coast.radio F)) :
    s ≤ (lighthouse D b v).stoneHeight x d := by
  apply le_csSup
  · refine ⟨max 0 (v / 4), ?_⟩
    rintro t (rfl|ht)
    · exact le_max_left ..
    exact le_trans ht.1 (le_max_right ..)
  refine Or.inr ⟨h,j⁻¹, ?_, ?_⟩
  · simp [lighthouse, Plaques.extend, D.plaques.denseRange_diagram.closure_range]
  · have : s • Shape.Depths.const (S:=S) 1 = Shape.Depths.const s := by
      funext i j; exact mul_one s
    simpa [lighthouse, this] using hn

lemma lighthouse_nonneg (D : Setting R) (b : Wall.Badge S R.home) (v : ℝ)
    (x : (Scene.residual S F).Strings) (d : D.Stone) :
    0 ≤ (lighthouse D b v).stoneHeight x d := by
  apply le_csSup
  · refine ⟨max 0 (v / 4), ?_⟩
    rintro t (rfl|ht)
    · exact le_max_left ..
    exact le_trans ht.1 (le_max_right ..)
  exact Or.inl rfl


namespace Kind

def get {V : Type*} (k : Kind) (t : Tip V) : V :=
  match k with
  | .apex => t.apex
  | .shallow => t.shallow
  | .deep => t.deep

theorem get_tip {V : Type*} (f : Snack K → V) (k : K) (j : Kind) :
    j.get (tip f k) = f (k,j) := by cases j <;> rfl

end Kind

lemma Sweet.le {κ : ℝ} {f : Snack K → ℝ} (h : Sweet κ f) (k : K) (j : Kind) :
    f (k,j) ≤ (tip f k).apex := by
  cases j
  · exact le_rfl
  · exact (h.good _).shallow_le
  · exact (h.good _).deep_le

lemma sweet_zero {κ : ℝ} (h : 0 ≤ κ) : Sweet κ (0 : Snack K → ℝ) where
  good k := by
    constructor
    · exact le_rfl
    · exact sub_self (0 : ℝ) ▸ h
    · exact le_rfl
    · exact sub_self (0 : ℝ) ▸ mul_nonneg (by norm_num) h
    · intro a; exact (lt_irrefl (0 : ℝ) a).elim
  excl h := (h ⟨rfl,rfl⟩).elim

lemma closed_sweet (κ : ℝ) :
    IsClosed { f : Snack K → ℝ | Sweet κ f } := by
  have tar (s : Snack K) : Continuous (fun f : Snack K → ℝ => f s) :=
    continuous_apply s
  let flat (k : K) := {f : Snack K → ℝ | (tip f k).Flat}
  have hf k : IsClosed (flat k) :=
    (isClosed_eq (tar (k,Kind.apex)) (tar (k,Kind.shallow))).inter
      (isClosed_eq (tar (k,Kind.apex)) (tar (k,Kind.deep)))
  apply isClosed_of_closure_subset
  intro f hf'
  have pass {s : Set (Snack K → ℝ)} (c : IsClosed s) (h : ∀ g, Sweet κ g → g ∈ s) :
      f ∈ s := closure_minimal (fun g => h g) c hf'
  constructor
  · intro k
    have a := tar (k,Kind.apex)
    have b := tar (k,Kind.shallow)
    have d := tar (k,Kind.deep)
    constructor
    · exact pass (isClosed_le b a) (fun _ h => (h.good k).shallow_le)
    · exact pass (isClosed_le (a.sub b) (continuous_const (y:=κ)))
        (fun _ h => (h.good k).shallow_high)
    · exact pass (isClosed_le d a) (fun _ h => (h.good k).deep_le)
    · exact pass (isClosed_le (a.sub d) (continuous_const (y:=2*κ)))
        (fun _ h => (h.good k).deep_high)
    · intro h
      have u := pass ((isClosed_le a b).union
        (isClosed_le (continuous_const (y:=κ)) (a.sub d))) (fun g s =>
          (le_or_gt (tip g k).apex (tip g k).shallow).imp_right (s.good k).safety)
      exact Or.resolve_left u h.not_ge
  · intro k l hk hl
    by_contra h
    have u := pass ((hf k).union (hf l)) (fun g s => by
      by_cases hk : (tip g k).Flat
      · exact Or.inl hk
      exact Or.inr (by_contra fun hl => h (s.excl hk hl)))
    exact Or.elim u hk hl

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
