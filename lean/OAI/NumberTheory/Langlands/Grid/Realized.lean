module

public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# The square-integrable scores realized on a grid

An additive commutative monoid, useful e.g. to sum a finite family on a grid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Grid

open Set MeasureTheory

variable {L Ω : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}

/-- A finite-variance score realized on the given grid. -/
structure Realized (G : Grid Ω L) where
  val : Score2 L
  prop : ∃ f, G.Realizes val.toScore f

namespace Realized

open Langlands

def constant (a : ℝ) : Realized G :=
  ⟨.constant a, _, G.realizes_constant a⟩

def ind {s : Set Ω} (hs : UpperEvent s) : Realized G :=
  ⟨.ind (G.cut s), _, G.realizes_ind hs⟩

/-- Shorter name. -/
abbrev Is (X : Realized G) (x : Ω → ℝ) :=
  G.Realizes X.val.toScore x

lemma is_constant (a : ℝ) : (constant (G := G) a).Is (fun _ => a) := G.realizes_constant a

lemma is_ind {s : Set Ω} (hs : UpperEvent s) :
    (ind (G := G) hs).Is (s.indicator fun _ => 1) := G.realizes_ind hs

instance : Zero (Realized G) := ⟨constant 0⟩

lemma is_zero : Is (G := G) 0 (fun _ => 0) := G.realizes_zero

variable {x y : Ω → ℝ} {X Y : Realized G}

instance : Add (Realized G) :=
  ⟨fun X Y => ⟨X.val + Y.val, by
    obtain ⟨_, hx⟩ := X.prop
    obtain ⟨_, hy⟩ := Y.prop
    exact ⟨_, hx.add hy⟩⟩⟩

@[simp] lemma val_add (X Y : Realized G) : (X + Y).val = X.val + Y.val := rfl

lemma Is.add (hx : X.Is x) (hy : Y.Is y) : (X + Y).Is (fun ω => x ω + y ω) :=
  Realizes.add hx hy

instance : Max (Realized G) :=
  ⟨fun X Y => ⟨X.val ⊔ Y.val, by
    obtain ⟨_, hx⟩ := X.prop
    obtain ⟨_, hy⟩ := Y.prop
    exact ⟨_, hx.sup hy⟩⟩⟩

@[simp] lemma val_sup (X Y : Realized G) : (X ⊔ Y).val = X.val ⊔ Y.val := rfl

lemma Is.sup (hx : X.Is x) (hy : Y.Is y) : (X ⊔ Y).Is (fun ω => x ω ⊔ y ω) :=
  Realizes.sup hx hy

instance : Min (Realized G) :=
  ⟨fun X Y => ⟨X.val ⊓ Y.val, by
    obtain ⟨_, hx⟩ := X.prop
    obtain ⟨_, hy⟩ := Y.prop
    exact ⟨_, hx.inf hy⟩⟩⟩

@[simp] lemma val_inf (X Y : Realized G) : (X ⊓ Y).val = X.val ⊓ Y.val := rfl

lemma Is.inf (hx : X.Is x) (hy : Y.Is y) : (X ⊓ Y).Is (fun ω => x ω ⊓ y ω) :=
  Realizes.inf hx hy

@[simp] lemma val_zero : (0 : Realized G).val = 0 := rfl

omit [CutOK L] in
@[ext] lemma ext (h : X.val = Y.val) : X = Y := by cases X; cases Y; congr

omit [CutOK L] in
lemma Is.ext (hx : X.Is x) (hy : Y.Is y) (h : ∀ ω, x ω = y ω) : X = Y :=
  Realized.ext (Score2.toScore_injective ((hx.eq_iff hy).mpr (.of_forall h)))

omit [CutOK L] in
lemma rep (X : Realized G) : ∃ x, X.Is x := X.prop

instance : AddCommMonoid (Realized G) where
  add_assoc X Y Z := by
    obtain ⟨_, hx⟩ := X.rep
    obtain ⟨_, hy⟩ := Y.rep
    obtain ⟨_, hz⟩ := Z.rep
    exact ((hx.add hy).add hz).ext (hx.add (hy.add hz)) fun _ => add_assoc ..
  zero_add X := ext (zero_add X.val)
  add_zero X := ext (add_zero X.val)
  add_comm X Y := ext (add_comm X.val Y.val)
  nsmul := nsmulRec

instance : MetricSpace (Realized G) :=
  MetricSpace.induced val (fun _ _ => ext) inferInstance

lemma continuous_val : Continuous (val (G := G)) :=
  (show Isometry (val (G := G)) from fun _ _ => rfl).continuous

lemma Is.dist (hx : X.Is x) (hy : Y.Is y) :
    dist X Y = Real.sqrt (∫ ω, (x ω - y ω)^2 ∂G.law) :=
  hx.d2 hy

lemma dist_add_right (X Y Z : Realized G) : dist (X + Z) (Y + Z) = dist X Y := by
  obtain ⟨_, hx⟩ := X.rep
  obtain ⟨_, hy⟩ := Y.rep
  obtain ⟨_, hz⟩ := Z.rep
  rw [(hx.add hz).dist (hy.add hz), hx.dist hy]
  simp

lemma continuous_add_right (Z : Realized G) : Continuous (· + Z) :=
  (Isometry.of_dist_eq (fun _ _ => dist_add_right ..)).continuous

lemma Is.nsmul (hx : X.Is x) (n : ℕ) : (n • X).Is (fun ω => n * x ω) := by
  induction n with
  | zero => simpa using (is_zero (G := G))
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    exact ih.add hx

lemma val_nsmul (X : Realized G) (n : ℕ) : (n • X).val = dilate (n : ℝ) X.val := by
  rw [Score2.dilate_eq]
  obtain ⟨_, hx⟩ := X.rep
  exact Score2.toScore_injective
    (((hx.nsmul n).eq_iff (hx.scale (Nat.cast_nonneg n))).mpr (.of_forall fun _ => rfl))


lemma pairing_add (X Y Z : Realized G) :
    pairing (X + Y).val Z.val = pairing X.val Z.val + pairing Y.val Z.val := by
  obtain ⟨_, hx⟩ := X.rep
  obtain ⟨_, hy⟩ := Y.rep
  obtain ⟨_, hz⟩ := Z.rep
  simp only [Score2.pairing_eq, (hx.add hy).pair hz, hx.pair hz, hy.pair hz, add_mul]
  exact integral_add (hx.integrable_mul hz X.val.l2 Z.val.l2) (hy.integrable_mul hz Y.val.l2 Z.val.l2)

lemma pairing_sum {ι : Type*} (s : Finset ι) (X : ι → Realized G) (Y : Realized G) :
    pairing (∑ i ∈ s, X i).val Y.val = ∑ i ∈ s, pairing (X i).val Y.val :=
  map_sum (⟨⟨fun Z : Realized G => pairing Z.val Y.val, zero_pairing Y.val⟩,
    fun _ _ => pairing_add _ _ Y⟩ : Realized G →+ ℝ) X s

lemma add_constant_neg (c : ℝ) :
    constant (G := G) c + constant (-c) = 0 :=
  ((is_constant c).add (is_constant (-c))).ext is_zero fun _ => add_neg_cancel c

lemma clip (X : Realized G) (c : ℝ) :
    X ⊓ constant c + (X ⊔ constant c) = X + constant c := by
  obtain ⟨_, hx⟩ := X.rep
  have h := is_constant (G := G) c
  exact ((hx.inf h).add (hx.sup h)).ext (hx.add h) fun _ => min_add_max ..


/-- Pairings with external scores and finite sums thereof are prices. -/
structure Price (p : Realized G → ℝ) : Prop where
  cts : Continuous p
  super (X Y : Realized G) : p X + p Y ≤ p (X + Y)
  nsmul (X : Realized G) (n : ℕ) : p (n • X) = n * p X
  const (X : Realized G) (c : ℝ) : p (X + constant c) = p X + p (constant c)
  cut (X : Realized G) (c : ℝ) : p (X ⊓ constant c) + p (X ⊔ constant c) = p (X + constant c)

lemma price_pairing (A : Score2 L) : Price (fun X : Realized G => pairing X.val A) where
  cts := continuous_val.pairing continuous_const
  super X Y := by
    simp only [Score2.pairing_eq]
    exact Score.pair_add_le X.val.l2 Y.val.l2 A.l2
  nsmul X n := by rw [val_nsmul, pairing_dilate _ _ (Nat.cast_nonneg n)]
  const X c := by
    let R := X.val.toScore.pairGrid A.toScore
    let X' : Realized R := ⟨X.val, _, Score.realizes_fst ..⟩
    let A' : Realized R := ⟨A, _, Score.realizes_snd ..⟩
    exact pairing_add X' (constant c) A'
  cut X c := by
    let R := X.val.toScore.pairGrid A.toScore
    let X' : Realized R := ⟨X.val, _, Score.realizes_fst ..⟩
    let A' : Realized R := ⟨A, _, Score.realizes_snd ..⟩
    rw [← clip X c]
    exact (pairing_add (X' ⊓ constant c) (X' ⊔ constant c) A').symm

lemma Price.sum {ι : Type*} (s : Finset ι) {p : ι → Realized G → ℝ} (hp : ∀ i, Price (p i)) :
    Price (fun X => ∑ i ∈ s, p i X) where
  cts := continuous_finsetSum _ fun i _ => (hp i).cts
  super X Y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hp i).super ..
  nsmul X n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hp i).nsmul ..
  const X c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hp i).const ..
  cut X c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hp i).cut ..

variable {p : Realized G → ℝ}

lemma Price.zero (hp : Price p) : p 0 = 0 := by simpa using hp.nsmul 0 0

lemma Price.super_sum (hp : Price p) {ι : Type*} (s : Finset ι) (X : ι → Realized G) :
    ∑ i ∈ s, p (X i) ≤ p (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.zero]
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (add_le_add le_rfl ih).trans (hp.super ..)

end Realized
end OAI.NumberTheory.Langlands.Grid
