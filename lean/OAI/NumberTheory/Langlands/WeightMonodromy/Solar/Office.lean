module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Revenue
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Peak
public import OAI.NumberTheory.Langlands.Bose.TestOps
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# A common ring and thermal heads

Modeling generic and local sheets over one common source ring; an Office
will come from arithmetic. A Ticket (source raw point) can be played at
any port by applying the ring map of the tag in question.

Two axioms on costs. First, generic dominance *pointwise*. Second,
a product-formula rule after paying for all entries' stamped house sizes.
Here the finite sum/measure of the offices will have total mass `M`;
at depth `b` stamps use rate `M*b`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

variable {R : Type} [CommRing R]

structure Port (R : Type) [CommRing R] where
  K : Type
  [field : Field K]
  T : Thermal K
  M : Model T
  cast : T.Tag → R →+* K

attribute [instance] Port.field

def Port.cost (P : Port R) (i : Index) (w : P.T.Sample i) (s : Sheet Space R) : EReal :=
  (P.T.p i w).cost (s.map (P.cast (P.T.tag i w)))

def Port.burn (P : Port R) {I : Type} (j : P.T.Tag)
    (s : Sheet Space (I → R)) : Sheet Space (I → P.K) :=
  s.map (fun v => P.cast j ∘ v)

structure Ticket (R : Type) (A : Row Wires) where
  dn (i : Index) : Sheet Space (A.Raw i.n → R)
  up (i : Index) : Sheet Space (A.Raw i.n → R)

variable {A B : Row Wires}

def Ticket.play (x : Ticket R A) (P : Port R) : P.T.Raw A where
  dn i j := P.burn j (x.dn i)
  up i j := P.burn j (x.up i)

def Ticket.pt (x : Ticket R A) (P : Port R) : P.M.sys A :=
  P.M.pt (x.play P)

structure Office (R V : Type) [CommRing R] where
  atV : V → Port R
  base : V
  marked : Finset V
  clone : ∀ v, v ∉ marked → atV v = atV base
  single : (atV base).T.Single
  hom : (atV base).T.Homogeneous
  wt : V → ℝ
  nonneg : ∀ v, 0 ≤ wt v
  mass : ℝ
  mass_pos : 0 < mass
  total : ∑ v ∈ marked, wt v = mass
  house : RingSeminorm R
  one : house 1 ≤ 1
  dom (i : Index) (s : Sheet Space R) (v : V) (w : (atV v).T.Sample i)
      (w' : (atV base).T.Sample i) :
    (atV v).cost i w s ≤ (atV base).cost i w' s
  balance (i : Index) (s s' : Sheet Space R)
      (stamp : Stamp (mass * i.b) house s s' 1)
      (u : ∀ v, (atV v).T.Sample i → ℝ)
      (int : ∀ v ∈ marked, Integrable (u v) ((atV v).T.μ i))
      (bound : ∀ v ∈ marked, ∀ w, (atV v).cost i w s ≤ u v w)
      (w' : (atV base).T.Sample i) :
    (atV base).cost i w' s' ≤ ↑((∑ v ∈ marked, wt v * ∫ w, u v w ∂((atV v).T.μ i)) / mass)

instance {V} : CoeFun (Office R V) (fun _ => V → Port R) := ⟨Office.atV⟩

namespace Office
variable {V : Type}

abbrev star (O : Office R V) : Port R := O O.base

end Office

section
variable (P : Port R) {I : Type}

@[simp] lemma Port.burn_shift (j : P.T.Tag) (x : Sheet Space (I → R)) (c : ℝ) :
    P.burn j (x.shift c) = (P.burn j x).shift c := Sheet.map_shift ..

@[simp] lemma Port.support_burn (j : P.T.Tag) (x : Sheet Space (I → R)) :
    (P.burn j x).support = x.support := Sheet.support_map ..

variable [Fintype I]

omit [Fintype I] in
lemma Port.last_burn (j : P.T.Tag) (x : Sheet Space (I → R)) (L : ℝ) :
    last L (P.burn j x) = P.burn j (last L x) := by
  rw [last, last, Port.burn_shift, burn, burn, Sheet.place_map]

lemma Port.cost_dot (i : Index) (w : P.T.Sample i) (x y : Sheet Space (I → R)) :
    P.cost i w (x.zipWith y dotProduct) =
      (P.T.p i w).cost
        ((P.burn (P.T.tag i w) x).zipWith (P.burn (P.T.tag i w) y) dotProduct) := by
  unfold cost burn
  rw [Sheet.map_zipWith, Sheet.zipWith_map_left, Sheet.zipWith_map_right]
  apply congrArg
  apply Sheet.zipWith_congr
  intro x _ y _
  simp [dotProduct]

lemma income_zero (x : Ticket R A) (i : Index) (w : P.T.Sample i)
    (r : Sheet Space (A.Raw i.n → R)) (t : ℝ) :
    income t 0 (x.play P) i w (P.burn (P.T.tag i w) r) =
      ↑(t/i.s) * P.cost i w ((x.dn i).zipWith r dotProduct) := by
  rw [income, earn, zero_mul, mul_zero, Rev.zero, Port.cost_dot]
  rfl

end

def Ticket.window (x y : Ticket R A) (J : ℝ) (i : Index) : Sheet Space R :=
  (x.dn i).zipWith ((y.up i).place (Bose.pt (i.s*J) 0 + ·)) dotProduct

lemma Ticket.price (x y : Ticket R A) (P : Port R) (J : ℝ) (i : Index) (w : P.T.Sample i) :
    P.T.price (x.play P) (y.play P) J i w =
      P.cost i w (x.window y J i) / i.s - ↑(J * logCard (A.Raw i.n)) := by
  rw [Thermal.price, window, Port.cost_dot, connect]
  simp only [play, Port.burn, Sheet.place_map]

lemma Office.dom_price {V} (O : Office R V) (x y : Ticket R A) (J : ℝ) (i : Index)
    (v : V) (w : (O v).T.Sample i) (w' : O.star.T.Sample i) :
    (O v).T.price (x.play _) (y.play _) J i w ≤
      O.star.T.price (x.play _) (y.play _) J i w' := by
  rw [Ticket.price, Ticket.price, div_eq_mul_inv, div_eq_mul_inv, ← EReal.coe_inv]
  have := i.s_pos
  apply add_le_add_left
  gcongr
  exact O.dom ..


instance : Zero (Ticket R A) := ⟨⟨fun _ => label 0 id, fun _ => label 0 id⟩⟩

@[simp] lemma Ticket.zero_play (P : Port R) : (0 : Ticket R A).play P = 0 := by
  apply Thermal.Raw.ext
  · funext i j
    exact map_label 0 id (P.cast j) id
  · funext i j
    exact map_label 0 id (P.cast j) id

@[simp] lemma Ticket.zero_pt (P : Port R) : (0 : Ticket R A).pt P = 0 := by
  rw [pt, zero_play, Model.pt_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
