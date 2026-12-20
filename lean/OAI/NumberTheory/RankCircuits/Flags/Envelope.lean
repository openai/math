/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Prox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- The output data of a unary Moreau optimization: minimizer
and incurred rate, legal on the whole point space. -/
structure Envelope (V : A.Obj) where
  P : V.Pt → V.Pt
  rent : V.Pt → g.R
  lp : Legal P
  lr : Legal rent
  rep : ∃ L : Tariff V, ∀ X, L.Best .unary (fun _ => X) (P X) (rent X)
  penalty (J : NSA.Obj.{3}) (x : J → V.Pt) : Richly x →
    Penalty (fun j => rent (x j) + (P (x j)).d (x j) ^ 2/2)

namespace Envelope

variable (E : Envelope V) (X Y : V.Pt)

@[cash_rule rhs, trop_trigger rent] theorem rent_nonneg : 0 ≤ E.rent X :=
  let ⟨L,b⟩ := E.rep
  L.nonneg (b X).rate

@[simp] theorem P_zero : E.P 0 = 0 :=
  let ⟨L,b⟩ := E.rep
  ((b _).unique (L.best_zero _)).1

@[simp] theorem rent_zero : E.rent 0 = 0 :=
  let ⟨L,b⟩ := E.rep
  ((b _).unique (L.best_zero _)).2

@[simp] theorem P_shift (a) : E.P (X.shift a) = (E.P X).shift a :=
  let ⟨_,b⟩ := E.rep
  ((b _).unique ((b X).shift a)).1

@[simp] theorem rent_shift (a) : E.rent (X.shift a) = E.rent X :=
  let ⟨_,b⟩ := E.rep
  ((b _).unique ((b X).shift a)).2

@[simp] theorem P_const (a) : E.P (V.const a) = V.const a := by simpa using E.P_shift 0 a

@[simp] theorem tr : (E.P X).tr = X.tr :=
  let ⟨_,b⟩ := E.rep
  (b X).tr.trans (Weights.E_const ..)

theorem mono : Monotone E.P :=
  let ⟨_,b⟩ := E.rep
  fun _ _ h => (b _).mono (b _) (fun _ => h)

theorem d : (E.P X).d (E.P Y) ≤ X.d Y :=
  let ⟨_,b⟩ := E.rep
  ((b X).d (b Y)).trans (Weights.E_const ..).le

theorem stable : Stable .unary (fun x => E.P (x .a)) where
  zero := E.P_zero
  tr _ := by rw [E.tr,Weights.E_unary]
  mono h := E.mono (h _)
  d _ _ := by rw [Weights.E_unary]; exact E.d ..

theorem box {X : V.Pt} {a : g.R} (h : X.box a) : (E.P X).box a :=
  E.stable.box _ (fun _ => h)

theorem norm : (E.P X).norm ≤ X.norm := by simpa using E.d X 0

theorem owe (a) : (E.P X).owe (E.P Y) a ≤ X.owe Y a := by
  simpa [Weights.E_const] using E.stable.owe (fun _ => X) (fun _ => Y) a

theorem tail (a) : (E.P X).tail (E.P Y) a ≤ X.tail Y a := by
  simpa [Weights.E_const] using E.stable.tail (fun _ => X) (fun _ => Y) a

theorem d₁ : (E.P X).d₁ (E.P Y) ≤ X.d₁ Y := by
  simpa [Weights.E_const] using E.stable.d₁ (fun _ => X) (fun _ => Y)

/-! ## Envelope cost -/

def cost := E.rent X + (E.P X).d X ^ 2/2

private theorem gain_cost {t : g.R} (p : 0 ≤ t) (q : t ≤ 1) :
    E.cost (X.seg Y t) +
      (E.P (X.seg Y t)).d ((E.P X).seg (E.P Y) t) ^ 2/2 +
      t*(1-t)*((E.P X).d (E.P Y) - X.d Y)^2/2
      ≤ (1-t)*E.cost X + t*E.cost Y := by
  obtain ⟨L,b⟩ := E.rep
  obtain ⟨z,r,u⟩ := L.seg (b X).rate (b Y).rate p q
  have g := (b (X.seg Y t)).gap r
  simp only [fid_diag] at g
  cash [(E.P X).d_seg_diag_sq_gap (E.P Y) X Y p q] unfold [cost]

/-- Moreau cost as loss. -/
def D : Loss V where
  toFun := E.cost
  legal_to := by
    suffices ∀ (p : V.Pt → V.Pt) (r : V.Pt → g.R), Legal p → Legal r →
        Legal (fun X => r X + (p X).d X ^ 2/2) from this _ _ E.lp E.lr
    intro p r hp hr; legal
  penalty := E.penalty
  convex X Y t p q := by cash [E.gain_cost X Y p q]
  shift _ _ := by simp [cost]
  sort X Y := by
    obtain ⟨L,b⟩ := E.rep
    obtain ⟨_,_,r,s,u⟩ := L.sort (b X).rate (b Y).rate
    have x := (b (X ⊓ Y)).le r
    have y := (b (X ⊔ Y)).le s
    simp only [fid_diag] at x y
    cash [(E.P X).d_sort (E.P Y) X Y] unfold [cost]
  nonneg _ := by unfold cost; cash
  zero := by simp [cost]

def space (A : Arena g) :=
  (A.ptSpace.hom A.ptSpace).prod
    ((A.ptSpace.hom (Space.witness (internalSpace Dyn.{0}))).prod (Loss.space A))

instance : Law (Envelope V) (space A) := Law.pull (fun E => (E.P,E.rent,E.D))
instance : AllLegal (Envelope V) := ⟨fun E I => ⟨E.lp I,E.lr I,legal_all E.D I⟩⟩

@[legal] theorem legal_P : Legal (@P _ A) := by
  legal_intro I v _hv e he
  exact he.1

@[legal] theorem legal_rent : Legal (@rent _ A) := by
  legal_intro I v _hv e he
  exact he.2.1

@[legal] theorem legal_D : Legal (@D _ A) := by
  legal_intro I v _hv e he
  exact he.2.2

theorem plot {I : Probe} {v : I → A.Obj} {e : ∀ i, Envelope (v i)} (hv : Plot v)
    (p : Plot (fun i => (e i).P)) (r : Plot (fun i => (e i).rent))
    (pn : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (x : ∀ j, (v (u j)).Pt), Richly x →
      Penalty (fun j => (e (u j)).rent (x j) + ((e (u j)).P (x j)).d (x j)^2/2)) :
    Plot e := by
  have d : Plot (fun i => (e i).D) :=
    Loss.plot (by dsimp only [D]; unfold cost; legal) pn
  exact ⟨p,r,d⟩

theorem D_eq : E.D X = E.rent X + (E.P X).d X ^ 2/2 := rfl

theorem gain {t : g.R} (p : 0 ≤ t) (q : t ≤ 1) :
    E.D (X.seg Y t) +
      (E.P (X.seg Y t)).d ((E.P X).seg (E.P Y) t) ^ 2/2 +
      t*(1-t)*((E.P X).d (E.P Y) - X.d Y)^2/2
      ≤ (1-t)*E.D X + t*E.D Y :=
  E.gain_cost X Y p q

theorem gap :
    E.D X + (E.P X).d (E.P Y) ^ 2/2 ≤ E.rent Y + (E.P Y).d X ^ 2/2 := by
  obtain ⟨_,b⟩ := E.rep
  rw [E.D_eq]; simpa using (b X).gap (b Y).rate

theorem movement : (E.P X).d X ^ 2 ≤ 2*E.D X := by cash [E.D_eq X]

theorem fixed_of_zero (h : E.D X = 0) : E.P X = X := by
  rw [← Pt.d_eq_zero]; cash [E.movement X]

theorem D_bound : 2*E.D X + (E.P X).norm ^ 2 ≤ X.norm ^ 2 := by
  have u := E.gap X 0
  simp at u; cash

theorem fixed_iff : E.P X = X ↔ E.D X = 0 := by
  refine ⟨fun h => ?_, E.fixed_of_zero X⟩
  have b := E.D_bound X
  rw [h] at b
  cash

theorem change_upper :
    2*(E.D Y - E.D X) ≤ (E.P X).d Y ^ 2 - (E.P X).d X ^ 2 := by
  cash [E.gap Y X,E.D_eq X]

/-- The passive-innovation inequality with metric movement slack. -/
theorem change_lower_move :
    (E.P X).d Y ^ 2 - (E.P X).d X ^ 2 - X.d Y ^ 2 +
      ((E.P X).d X - (E.P Y).d Y)^2 ≤ 2*(E.D Y - E.D X) := by
  have u := X.d_quad (E.P X) Y (E.P Y)
  rw [X.d_comm (E.P X),Y.d_comm (E.P Y),X.d_comm (E.P Y)] at u
  cash [E.gap X Y,E.D_eq Y]

/-- Instead with metric contraction slack. -/
theorem change_lower_d :
    (E.P X).d Y ^ 2 - (E.P X).d X ^ 2 - X.d Y ^ 2 +
      (X.d Y - (E.P X).d (E.P Y))^2 ≤ 2*(E.D Y - E.D X) := by
  cash [E.gap X Y,E.D_eq Y,(E.P X).d_quad (E.P Y) X Y]

theorem change_lower :
    (E.P X).d Y ^ 2 - (E.P X).d X ^ 2 - X.d Y ^ 2 ≤ 2*(E.D Y - E.D X) := by
  cash [E.change_lower_move X Y]

def radius := (2*E.D X).sqrt
@[legal] theorem legal_radius : Legal (@radius _ A) := by unfold radius; legal

@[cash_rule rhs, trop_trigger radius]
theorem radius_props : 0 ≤ E.radius X ∧ E.radius X ^ 2 = 2*E.D X := by
  simpa only [radius,max_eq_left (show 0 ≤ 2*E.D X by cash)] using (2*E.D X).sqrt_props

theorem radius_le : E.radius X ≤ X.norm := by cash [E.D_bound X]
theorem movement_le : (E.P X).d X ≤ E.radius X := by cash [E.movement X]

theorem radius_triangle : E.radius Y ≤ E.radius X + X.d Y := by
  cash [E.change_upper X Y,(E.P X).d_triangle X Y,E.movement_le X]

theorem abs_radius_sub : |E.radius X - E.radius Y| ≤ X.d Y := by
  cash [E.radius_triangle X Y,E.radius_triangle Y X,X.d_comm Y]

theorem abs_D_sub : |E.D X - E.D Y| ≤ (E.radius X + E.radius Y)/2 * X.d Y := by
  cash [E.abs_radius_sub X Y]

section
variable (w : Weights) (Z : Pin → V.Pt)

theorem innovation_gap :
    E.D X + fid w Z (E.P X) - fid w Z X - X.d (E.P X)^2/2
      ≤ w.E (fun i => E.D (Z i)) := by
  unfold fid; focus_sum; intro i
  rw [X.d_comm (E.P X)]
  cash [E.change_lower X (Z i)]

theorem innovation (h : fid w Z X + X.d (E.P X)^2/2 ≤ fid w Z (E.P X)) :
    E.D X ≤ w.E (fun i => E.D (Z i)) := by cash [E.innovation_gap X w Z]

theorem prox_innovation [A.BoxCompact] (L : Loss V) (h : ∀ x, L (E.P x) ≤ L x) :
    E.D (L.prox w Z) ≤ w.E (fun i => E.D (Z i)) :=
  E.innovation _ w Z (by cash [h (L.prox w Z),L.gap w Z (E.P (L.prox w Z))])

end
end Envelope

namespace Loss
variable [A.BoxCompact] (L : Loss V)

theorem penalty_envelope {I : NSA.Obj.{3}} {v : I → A.Obj} {l : ∀ i, Loss (v i)}
    {x : ∀ i, (v i).Pt} (hl : Petit l) (hx : Richly x) :
    Penalty (fun i =>
      l i ((l i).prox .unary (fun _ => x i)) +
        ((l i).prox .unary (fun _ => x i)).d (x i)^2/2) := by
  have hv := Pt.petit_ambient hx
  obtain ⟨b,p,m⟩ := Pt.bounded_large hv.legal hx.legal
  refine (minted_box_petit v (fun _ => b) hv (by rich) (fun _ => p)).stocked.penalty
    (fun i Y => l i Y + Y.val.d (x i)^2/2) (fun i Y => ?_) (fun i => ?_) (by rich)
  · simpa only [fid_diag] using (l i).prox_le .unary (fun _ => x i) Y
  · exact ⟨⟨_,((l i).stable .unary).box _ (fun _ => m i)⟩,rfl⟩

def envelope : Envelope V where
  P X := L.prox .unary (fun _ => X)
  rent X := L (L.prox .unary (fun _ => X))
  lp := by legal
  lr := by legal
  penalty _ _ hx := penalty_envelope (l := fun _ => L) (by rich) hx
  rep := ⟨_,fun _ => L.prox_best ..⟩

@[legal] theorem legal_envelope :
    Legal (fun (v : A.Obj) (l : Loss v) => l.envelope) := by
  legal_intro I v hv l hl
  apply Envelope.plot hv <;> dsimp only [envelope]
  · legal
  · legal
  · intro _ _ _ hx
    exact penalty_envelope (by rich) hx

variable (X Y : V.Pt)

@[simp] theorem rent_eq : L.envelope.rent X = L (L.envelope.P X) := rfl

theorem envelope_eq :
    L.envelope.D X = L (L.envelope.P X) + (L.envelope.P X).d X ^ 2/2 := rfl

theorem envelope_gap :
    L.envelope.D X + (L.envelope.P X).d Y ^ 2/2 ≤ L Y + Y.d X ^ 2/2 := by
  rw [envelope_eq]
  simp only [envelope]
  simpa using L.gap .unary (fun _ => X) Y

theorem envelope_le :
    L.envelope.D X ≤ L Y + Y.d X ^ 2/2 := by cash [L.envelope_gap X Y]

theorem envelope_le_self : L.envelope.D X ≤ L X := by simpa using L.envelope_le X X

@[simp] theorem envelope_zero : L.envelope.D X = 0 ↔ L X = 0 := by
  constructor
  · intro h
    rw [L.envelope_eq,L.envelope.fixed_of_zero X h] at h
    simpa using h
  · intro h; cash [L.envelope_le_self X]

theorem prox_diag (w : Weights) :
    L.prox w (fun _ => X) = L.envelope.P X := by
  apply prox_eq
  rw [fid_diag,fid_diag,← envelope_eq]
  exact L.envelope_le ..

theorem prox_unary (Z : Pin → V.Pt) :
    L.prox .unary Z = L.envelope.P (Z .a) := by
  apply prox_eq
  rw [fid_unary,fid_unary,← envelope_eq]
  exact L.envelope_le ..

section
variable {B : Arena g} [B.BoxCompact] {U : B.Obj}
    (M : Loss U) (i : V.Iso U) (e : ∀ Y, M (i Y) = L Y)
include e

theorem envelope_P_map : M.envelope.P (i X) = i (L.envelope.P X) :=
  (L.map_prox .unary (fun _ => X) M i e).symm

theorem envelope_map : M.envelope.D (i X) = L.envelope.D X := by
  rw [envelope_eq,envelope_eq,L.envelope_P_map _ _ _ e,e,i.d]

end
end Loss
end OAI.NumberTheory.RankCircuits.Arena
