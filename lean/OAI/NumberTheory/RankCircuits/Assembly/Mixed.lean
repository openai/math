module

public import OAI.NumberTheory.RankCircuits.Assembly.Grab

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Arena

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y Z : V.Pt) {k : g.R}

/-- Crossed grab gain from any reward, if supermodular and shift-covariant. -/
theorem grab_gain {reward : V.Pt → g.R}
    (sort : ∀ P Q, reward P + reward Q ≤ reward (P ⊓ Q) + reward (P ⊔ Q))
    {c : g.R} (shift : ∀ (P : V.Pt) (t : g.R), reward (P.shift t) = reward P+t*c)
    (hk : 0 ≤ k) :
    reward X + reward Y ≤ reward (X.grab Y k) + reward (Y.grab X k) := by
  have h (P Q : V.Pt) :
      reward P + reward (Q ⊓ P.shift k) ≤ reward (P.grab Q k) + reward (P ⊓ Q.shift k) := by
    have e : P.shift (-k) ⊓ (Q ⊓ P.shift k) = (P ⊓ Q.shift k).shift (-k) := by
      flat P Q; cash
    have t := sort (P.shift (-k)) (Q ⊓ P.shift k)
    rw [e,shift,shift] at t
    unfold Pt.grab
    cash
  cash [h X Y,h Y X]

theorem grab_pair (hk : 0 ≤ k) :
    X.pair Z + Y.pair Z ≤ (X.grab Y k).pair Z + (Y.grab X k).pair Z :=
  grab_gain X Y (reward:=fun P => P.pair Z) (fun P Q => by simpa using P.pair_sort Z Q Z)
    (fun P => P.shift_pair Z) hk

theorem grab_contract (hk : 0 ≤ k) :
    (X.grab Y k).d Z ^ 2 + (Y.grab X k).d Z ^ 2 ≤ X.d Z ^ 2 + Y.d Z ^ 2 := by
  have n : (X.grab Y k).norm ^ 2 + (Y.grab X k).norm ^ 2 ≤ X.norm ^ 2 + Y.norm ^ 2 := by
    unfold Pt.grab
    flat X Y with x y
    let u := max (x + -k) (min y (x + k))
    let v := max (y + -k) (min x (y + k))
    change u^2+v^2 ≤ _
    have s : u+v=x+y := by cash
    have r : |u-v| ≤ |x-y| := by cash
    cash -zeta only [congrArg (·^2) s, sq_le_sq.mpr r]
  simp only [Pt.d_sq]
  cash [grab_pair X Y Z hk]

private theorem pair_bound {X Y U V' : V.Pt} (h : X ≤ Y.shift k) (e : V' ≤ U) :
    X.pair U + Y.pair V' - Y.pair U - X.pair V' ≤ k*(U.tr-V'.tr) := by
  have a := X.pair_sort U (Y.shift k) V'
  simp only [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr e, sup_eq_left.mpr e,
    Pt.shift_pair] at a
  cash

theorem pair_mixed (U V' : V.Pt) (h : X ≤ Y.shift k) (j : Y ≤ X.shift k) :
    X.pair U + Y.pair V' - Y.pair U - X.pair V' ≤ k*U.d₁ V' := by
  rw [show U.d₁ V' = (U.tr-(U ⊓ V').tr) + (V'.tr-(U ⊓ V').tr) by flat U V'; cash]
  cash [pair_bound h (inf_le_left (a:=U) (b:=V')), pair_bound j (inf_le_right (a:=U) (b:=V'))]

theorem d_mixed (U V' : V.Pt) (h : X ≤ Y.shift k) (j : Y ≤ X.shift k) :
    X.d U ^ 2 + Y.d V' ^ 2 ≤ Y.d U ^ 2 + X.d V' ^ 2 + 2*k*U.d₁ V' := by
  simp only [Pt.d_sq]
  cash [pair_mixed Y X U V' j h]

theorem grab_mixed (U V' : V.Pt) (hk : 0 ≤ k) :
    (X.grab Y k).d U ^ 2 + (Y.grab X k).d V' ^ 2 ≤
      X.d U ^ 2 + Y.d V' ^ 2 + 2*k*U.d₁ V' := by
  have l : Y ≤ (Y.grab X k).shift k := by unfold Pt.grab; flat X Y; cash
  cash [grab_contract X Y U hk, d_mixed Y _ U V' l (Y.grab_le X k hk)]

/-- Geometry of marked replay. X,Y,T already transported; F' is the marked
side of the grab exchange between Y and F with radius k. -/
theorem replay_sq (T X' Y' T' F : V.Pt) (hk : 0 ≤ k) :
    let F' := F.grab Y k
    let G := Y.grab F k
    G.d T ^ 2 - Y.d X ^ 2 ≤ F.d T' ^ 2 - F'.d X' ^ 2 +
      ((Y.d T ^ 2 - Y'.d T' ^ 2) - (Y.d X ^ 2 - Y'.d X' ^ 2)) +
      2*(F'.d Y' * X'.d T' + k*T.d₁ T') := by
  intro F' G
  cash [grab_mixed Y F T T' hk, F'.d_quad Y' T' X', X'.d_comm T']

theorem grab_rest (Y' F R : V.Pt) (hk : 0 ≤ k) (h : F ≤ R.shift k) (l : R ≤ F.shift k) :
    (F.grab Y k).d Y' ≤ (2*k*Y.d₁ Y').sqrt + 2*R.d Y' := by
  have r : F.grab R k = R := by unfold Pt.grab; flat F R using h,l; cash
  have p := Y.d_grab_gap Y' F k hk
  have q : (F.grab Y k).d (F.grab Y' k) ≤ (2*k*Y.d₁ Y').sqrt := by
    cash [Scale.R.sqrt_props (2*k*Y.d₁ Y'), Y.gap_le_d₁ Y' (2*k)]
  have u := R.d_grab Y' F k
  rw [r] at u
  cash [(F.grab Y k).d_triangle (F.grab Y' k) Y', (F.grab Y' k).d_triangle R Y',
    R.d_comm (F.grab Y' k)]
