module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
public import OAI.NumberTheory.Langlands.AG.Space.External
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# Integration of equivariant chain classes (cyc:integral)

Already in MarkerIntegralAPI: a fixed-input mass with the crucial normalizing
equation for every marked point. Here:

* That normalization **characterizes** integrated degree on the (unmarked)
  top group.
* Pulled classes integrate to their ordinary degree.
* Step factorization.

This includes proper independent factors and uses the rational Haar weights
corresponding to a label of total measure one.
-/

@[expose] public section
noncomputable section
open CategoryTheory Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k]

-- Two pullbacks augmented by independent factors.
section
variable {T U X Z : Space k} {a : U ⟶ Z} {b : U ⟶ T} {f : Z ⟶ X} {g : T ⟶ X}

lemma extra (s : IsPullback a b f g) (Y : Space k) :
    IsPullback (prod.map a (𝟙 Y)) (prod.fst ≫ b) (prod.fst ≫ f) g :=
  (prod.map_fst_pb a Y).flip.paste_vert s

lemma double (s : IsPullback a b f g) (Y V : Space k) :
    IsPullback (prod.map a (@prod.snd _ _ Y V))
      (prod.map b prod.fst) (prod.fst ≫ f) (prod.fst ≫ g) := by
  refine .mk' (by change prod.fst ≫ a ≫ f = prod.fst ≫ b ≫ g; rw [s.w]) ?_ ?_
  · intro Q m n e h
    apply prod.hom_ext
    · apply s.hom_ext
      · exact congrArg (· ≫ prod.fst) e
      · exact congrArg (· ≫ prod.fst) h
    · have e' := congrArg (· ≫ prod.snd) e
      have h' := congrArg (· ≫ prod.snd) h
      exact prod.hom_ext h' e'
  · intro Q m n e
    exact ⟨prod.lift (s.lift (m ≫ prod.fst) (n ≫ prod.fst) e)
      (prod.lift (n ≫ prod.snd) (m ≫ prod.snd)),
      prod.hom_ext (s.lift_fst ..) rfl, prod.hom_ext (s.lift_snd ..) rfl⟩
end

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w v : List (Step n E)}
  {t l : ℕ} {Y Z : Space k}

variable (p σ w l Y)
abbrev source := @prod.fst _ _ _ Y ≫ chain.src p k w
abbrev bare := returnLeg.base w l (latSpace.F p k n 1 σ) (𝟙 _)
abbrev host := @prod.fst _ _ _ Y ≫ bare p σ w l

variable [ChowBM k] [Biv (Space k)] [Good (pt k)]
def number : A (pt k) →ₗ[ℚ] ℚ :=
  (ptDeg k).comp (Op.onClass (ptClass k) _)

variable {p σ w l Y}

def scalar (α : Op (source p w Y)) : ℚ :=
  number (A.pull (latSpace.stdHom ..) (α.post _ (Category.comp_id _)))

def insertSteps (α : Op (source p w Y)) (β : Op (source p v Z)) :
    Op (source p (w ++ v) (Y ×ₛ Z)) :=
  α.thenAs (β.base (double (chain.isPullback ..).flip Y Z)) rfl

variable (σ l)
variable [JetOrientation p k n E]

variable (p w) in
abbrev dropOrient :=
  returnLeg.orientDrop w l (latSpace.F p k n 1 σ) (𝟙 _)

/-- Pull along path, i.e. base twist followed by adding clutch. -/
def carry (α : Op (source p w Y)) : Op (host p σ w l Y) :=
  (α.base (extra (pb.isPullback ..) Y)).thenAs
    ((dropOrient p σ w l).base (prod.map_fst_pb _ Y)) rfl

variable (p w Y)

/-- Fixed-input recipe for integrated degree on the top group. -/
def tally : Op (host p σ w l Y) →ₗ[ℚ] ℚ :=
  number.comp ((Vent.mass (b := bare p σ w l)
    (latSpace.stdHom ..) (pb.snd ..) (dropOrient p σ w l)).comp (Op.postₗ prod.fst rfl))

variable [MarkerOrientation p k n E]
variable {p σ w Y} (t)

abbrev pin (W : Space k) (y : pt k ⟶ Y) : W ⟶ W ×ₛ Y :=
  prod.lift (𝟙 _) (W.toPt ≫ y)

def bead (x : pt k ⟶ marked p k σ w) : Op (bare (k := k) p σ w l) :=
  (J.levelIndex p k n σ t : ℚ)⁻¹ • uBranch.deposit t l x

/-- Contribution of a marked point (x,y): push all incidence sheets,
each with calibrated orientation and weight Haar volume at precision t. -/
def peg (x : pt k ⟶ marked p k σ w) (y : pt k ⟶ Y) :
    Op (host p σ w l Y) :=
  (bead t l x).post (pin _ y) rfl

variable (p σ w Y)
def Peg (α : Op (host p σ w l Y)) : Prop :=
  ∃ (a t : ℕ) (x : pt k ⟶ marked p k σ w) (y : pt k ⟶ Y),
    MarkRange w a t l ∧ marked.MapsBounded x a ∧ α = peg t l x y


/-- Top degree spanned by pegs; even a linear encoding by the auxiliary points alone. -/
def Shelf : Prop :=
  (∀ α : Op (host p σ w l Y), α.HasDegree (-jetDim n E l : ℤ) →
    α ∈ Submodule.span ℚ {β | Peg p σ w l Y β}) ∧
  ∃ f : Op Y.toPt →ₗ[ℚ] Op (host p σ w l Y),
    ∀ {a t : ℕ} {x : pt k ⟶ marked p k σ w}, MarkRange w a t l → marked.MapsBounded x a →
      ∀ y : pt k ⟶ Y, f ((Op.unit _).post y rfl) = peg t l x y

variable {p σ w Y l}

def raise {m : ℕ} (h : (l : ℕ∞) ≤ m) :
    Op (host p σ w l Y) →ₗ[ℚ] Op (host p σ w m Y) :=
  (Op.thenAsₗ ?_).flip ((returnLeg.orientLower w (latSpace.F p k n 1 σ) (𝟙 _) h).base
    (prod.map_fst_pb _ Y))
where finally
  change prod.fst ≫ returnLeg.lower .. ≫ bare p σ w l = prod.fst ≫ returnLeg.base ..
  rw [bare, returnLeg.lower_base]

variable (p k n E) [Finite E]

structure Rule : Prop where
  peg_top {σ : Equiv.Perm E} {w : List (Step n E)} {l} {Y : Space k}
    (per : BProper Y.toPt)
    {α} (h : Peg p σ w l Y α) :
    α.HasDegree (-jetDim n E l : ℤ) ∧ tally p σ w l Y α = 1
  peg_span {σ : Equiv.Perm E} {w : List (Step n E)}
    (rank : ∀ s ∈ w, s.rank = 1) (neu : Neutral σ w) :
    ∀ᶠ l in atTop, ∀ {Y : Space k}, BProper Y.toPt →
      Shelf p σ w l Y
  peg_raise {σ : Equiv.Perm E} {w : List (Step n E)} {l m : ℕ} {Y : Space k}
    (per : BProper Y.toPt)
    {a t : ℕ} {x : pt k ⟶ marked p k σ w}
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    (h : (l : ℕ∞) ≤ m) (y : pt k ⟶ Y) :
    raise h (peg t l x y) = peg t m x y
  carry_degree (σ : Equiv.Perm E) {w : List (Step n E)} (l) {Y : Space k}
    (per : BProper Y.toPt)
    {α : Op (source p w Y)} {i} (h : α.HasDegree i) :
    (carry σ l α).HasDegree (i - jetDim n E l)
  tally_carry (σ : Equiv.Perm E) {w : List (Step n E)} (l) {Y : Space k}
    (per : BProper Y.toPt) (α : Op (source p w Y)) :
    tally p σ w l Y (carry σ l α) = scalar α
  insert_degree {w v : List (Step n E)} {Y Z : Space k}
    (py : BProper Y.toPt) (pz : BProper Z.toPt)
    {α : Op (source p w Y)} {β : Op (source p v Z)} {i j}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    (insertSteps α β).HasDegree (i+j)
  product {w v : List (Step n E)} {Y Z : Space k}
    (py : BProper Y.toPt) (pz : BProper Z.toPt)
    (α : Op (source p w Y)) (β : Op (source p v Z)) :
    scalar (insertSteps α β) = scalar α * scalar β

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
