module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Rotor
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Hall on raw wires -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable {J : Type} [Fintype J]

theorem trace (X : Cord d) (hd : d.Open) (h : X.Pos) :
    ∃ p, (∀ i, 0 < p i) ∧ price X p = 0 := by
  have := hd.ci
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto d.U
  refine ⟨fun i => if 0 < d.scale i * X.unit i then
    1 / ((g i : ℝ) + 1) * (d.scale i * X.unit i) else 1,
    fun _ => by dsimp only; split <;> positivity,?_⟩
  rw [price, Desk.price, ←map_zero (Bud.bill _), Bud.lot_eq_bill]
  apply (tendsto_one_div_add_atTop_nhds_zero_nat.comp hg).congr'
  filter_upwards [hd.pos, h] with i hi hi'
  rw [ite_eq_left (mul_pos hi hi'), mul_div_cancel_right₀ _ (mul_pos hi hi').ne']
  rfl

variable (X P Z D H : Cord d)

def relay (q : D.Arr (P*H)) (f : (X*P).Arr Z) : (X*D).Arr (Z*H) :=
  fun i => Palet.plug (q i) (f i)

def trap (q : D.Arr (P*H)) (f : (X*P).Arr Z) (B : Z.Cut) :=
  (X*D).pre _ (relay X P Z D H q f) (Z.frame H B)

def cast (f : (X*P).Arr Z) : (X*D*P).Arr (Z*D) :=
  fun i => Gadget.castAlong (f i) _


def castBox (f : (X*P).Arr Z) (A : (X*D).Cut) (S : P.Cut) :=
  (X*D*P).send _ (cast X P Z D f) ((X*D).rect P A S)

variable {X Z D H}

def Compatible (X Y Z : Cord d) :=
  ∀ᶠ i in d.U.f, Z.unit i = X.unit i * Y.unit i

structure Sharp (Y : Cord d) (S : J → P.Cut) (s : ℝ)
    (q : J → D.Arr (P*H)) : Prop extends Powered Y s D H where
  fits (j : J) : D.send _ (q j) ⊤ ≤ P.frame H (S j)
  hall (X Z : Cord d) (hx : X.Pos) (hz : Compatible X Y Z)
    (f : (X*P).Arr Z) (A : X.Cut) (B : J → Z.Cut) :
    ∃ E : Cord d, Tariff.Battery E ∧ ∃ U, U ≤ X.frame E A ∧
      (X*E).loss (X.frame E A) U +
        s⁻¹ • ∑ j, (Z*E).loss (castBox X P Z E f U (S j)) (Z.frame E (B j)) ≤
      (X*D).loss (X.frame D A) (Finset.univ.inf fun j => trap X P Z D H (q j) f (B j))

theorem price_sum (X : Cord d) (p : J → I → ℝ) :
    ∑ j, price X (p j) = price X (fun i => ∑ j, p j i) := by
  simp only [price, Desk.price, div_eq_mul_inv, Finset.sum_mul, Bud.lot_sum]


private theorem total {Y E : Cord d} (hd : d.Open) (hx : X.Pos) (hz : Compatible X Y Z)
    {k : I → ℝ} {s : ℝ} (hk : ∀ᶠ i in d.U.f, k i = 1 / (s * Y.unit i))
    (hD : ∀ i, D.unit i = 1) (hE : ∀ i, E.unit i = 1)
    {a : I → ℝ} {b : J → I → ℝ} {c e : I → ℝ} (he : price X e = 0)
    (h : ∀ i, a i + k i * ∑ j, b j i ≤ c i + e i) :
    price (X*E) a + s⁻¹ • (∑ j, price (Z*E) (b j)) ≤ price (X*D) c := by
  rw [price_sum]
  conv_rhs => rw [←add_zero (price ..), ←he]
  unfold price Desk.price
  rw [←Bud.lot_smul, ←Bud.lot_add, ←Bud.lot_add]
  apply Bud.lot_mono
  filter_upwards [hd.pos,hx,hz,hk] with i hd' hx' hz' hk'
  change _ / (_ * (_ * E.unit i)) + _ * (_ / (_ * (Z.unit i * E.unit i))) ≤
    _ / (_ * (_ * D.unit i)) + _
  rw [hD,hE,hz',mul_one,mul_one, ←add_div]
  apply le_trans _ (div_le_div_of_nonneg_right (h i) (mul_pos hd' hx').le)
  exact le_of_eq (by rw [hk', one_div]; simp only [div_eq_mul_inv,mul_inv_rev]; ring)


theorem sharp [SemiRotorKit.{0,0}] (Y : Cord d) (hd : d.Open) (hy : Y.Pos)
    (S : J → P.Cut) {s : ℝ} (hs : 0 < s) :
    ∃ D H : Cord d, ∃ q : J → D.Arr (P*H), Sharp P Y S s q := by
  let k (i) := if 0 < Y.unit i then 1 / (s * Y.unit i) else 1
  have kp (i) : 0 < k i := by unfold k; split <;> positivity
  have hk : ∀ᶠ i in d.U.f, k i = 1 / (s * Y.unit i) := hy.mono fun _ h => ite_eq_left h
  choose D H q hD hH fits tick using fun i =>
    many (d.g i) (hd.on i).toReady (fun j => S j i) (kp i)
  refine ⟨⟨D,fun _ => 1⟩,⟨H,k⟩,fun j i => q i j,
    ⟨⟨.of_forall fun _ => rfl, .of_forall hD⟩, hk, .of_forall hH⟩,
    fun j i => fits i j,?_⟩
  intro X Z hx hz f A B
  obtain ⟨e,ep,he⟩ := trace X hd hx
  choose E U hE hU each using fun i => tick i (A i) (f i) (fun j => B j i) (ep i)
  refine ⟨⟨E,fun _ => 1⟩,⟨.of_forall fun _ => rfl,.of_forall hE⟩, U,hU,?_⟩
  apply total hd hx hz hk (fun _ => rfl) (fun _ => rfl) he
  intro i
  rw [Finset.inf_apply]
  exact each i


variable {P} {s : ℝ}

/-- Single-channel pulse. -/
structure Single (q : GatePulse P) (S : P.Cut) (s : ℝ) : Prop
    extends Powered P s q.D q.E where
  fits : q.D.send _ q.val ⊤ ≤ P.frame q.E S
  ticket (X Z : Cord d) (hx : X.Pos) (hz : Compatible X P Z)
    (f : (X*P).Arr Z) (A : X.Cut) (B : Z.Cut) :
    ∃ E : Cord d, Tariff.Battery E ∧ ∃ U, U ≤ X.frame E A ∧
      (X*E).loss (X.frame E A) U +
        s⁻¹ • (Z*E).loss (castBox X P Z E f U S) (Z.frame E B) ≤
      (X*q.D).loss (X.frame q.D A) (trap X P Z q.D q.E q.val f B)

theorem single [SemiRotorKit.{0,0}] (hd : d.Open) (hp : P.Pos) (S : P.Cut)
    (hs : 0 < s) : ∃ q : GatePulse P, Single q S s := by
  obtain ⟨D,H,q,h⟩ := sharp P P hd hp (fun _ : Unit => S) hs
  refine ⟨⟨D,H,q ()⟩,h.toPowered,h.fits (),?_⟩
  intro X Z hx hz f A B
  have := h.hall X Z hx hz f A (fun _ => B)
  simpa using this


theorem powered_pos (p : Powered P s D H) (hp : P.Pos) (hs : 0 < s) : H.Pos := by
  filter_upwards [p.unit,hp] with i hi hi'
  rw [hi]
  positivity

theorem powered_rich [Rich P] (p : Powered P s D H) (hs : 0 < s) : Rich H :=
  rich_of H (clear P) (pure_weighs (powered_pos p (up P) hs) p.rank)

/-- Pulse rate as standalone. -/
theorem base (p : Powered P s D H) (hp : P.Pos) (hs : 0 < s) :
    ∀ᶠ i in d.U.f, D.unit i = s * (P*H).unit i := by
  filter_upwards [p.battery.one,p.unit,hp] with i h k l
  change _ = _ * (P.unit i * _)
  rw [h,k,←mul_assoc,one_div,mul_inv_cancel₀ (mul_pos hs l).ne']

/-- Pulse rate after horizontal multiplication. -/
theorem ratio (p : Powered P s D H) (hp : P.Pos) (hs : 0 < s)
    (h : Compatible X P Z) :
    ∀ᶠ i in d.U.f, (X*D).unit i = s * (Z*H).unit i := by
  filter_upwards [h,base p hp hs] with i hi hi'
  change X.unit i * _ = _ * (Z.unit i * _)
  rw [hi',hi,mul_left_comm,mul_assoc (X.unit i)]; rfl

theorem compatible (X P : Cord d) : Compatible X P (X*P) := .of_forall fun _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
