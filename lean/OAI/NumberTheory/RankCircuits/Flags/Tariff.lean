module
public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Dynamo Tally
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

section
variable (w : Weights) (X : Pin → V.Pt) (Y Z : V.Pt)

def fid := w.E (fun i => Y.d (X i)^2) / 2

@[legal] theorem legal_fid : Legal (@fid _ A) := by unfold fid; legal

@[cash_rule rhs, trop_trigger fid] theorem fid_nonneg : 0 ≤ fid w X Y := by
  unfold fid; focus_sum; intro; cash

theorem fid_seg {t : g.R} (p : 0 ≤ t) (q : t ≤ 1) :
    fid w X (Y.seg Z t) ≤
      (1-t)*fid w X Y + t*fid w X Z - t*(1-t)*Y.d Z ^ 2/2 := by
  unfold fid; focus_sum
  intro i; cash [Y.d_seg_sq Z (X i) p q]

@[simp] theorem fid_diag : fid w (fun _ => Z) Y = Y.d Z ^ 2/2 := by
  rw [fid,Weights.E_const]

theorem fid_unary : fid .unary X Y = Y.d (X .a) ^ 2/2 := by
  rw [fid,Weights.E_unary]

end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem le_by_small {a b : K} (c : K) (h : ∀ t, 0 < t → t < 1 → a ≤ b + c*t) :
    a ≤ b := by
  by_contra! q
  let t := (a-b)/(a-b+|c|+1)
  have p : 0 < t := by cash
  have u : t*(a-b+|c|+1) = a-b := div_mul_cancel₀ (a-b) (by cash)
  cash -zeta [h t p (by cash)]

end

/-- A possibly infinite loss, presented by a relation of prices.
No requirement to be upward closed or single-valued. -/
structure Tariff (V : A.Obj) where
  rate : V.Pt → g.R → Prop
  nonneg {X c} : rate X c → 0 ≤ c
  zero : rate 0 0
  shift {X c} : rate X c → ∀ a, rate (X.shift a) c
  seg {X Y c e} : rate X c → rate Y e → ∀ {t : g.R}, 0 ≤ t → t ≤ 1 →
    ∃ z, rate (X.seg Y t) z ∧ z ≤ (1-t)*c+t*e
  sort {X Y c e} : rate X c → rate Y e →
    ∃ z w, rate (X ⊓ Y) z ∧ rate (X ⊔ Y) w ∧ z+w ≤ c+e

def Loss.tariff (L : Loss V) : Tariff V where
  rate X c := L X = c
  nonneg := by rintro _ _ rfl; cash
  zero := L.zero
  shift := by rintro _ _ rfl; exact L.shift _
  seg := by rintro _ _ _ _ rfl rfl t p q; exact ⟨_,rfl,L.convex _ _ p q⟩
  sort := by rintro _ _ _ _ rfl rfl; exact ⟨_,_,rfl,rfl,L.sort ..⟩

namespace Tariff

/-- Optimizing output and incurred rate. -/
structure Best (L : Tariff V) (w : Weights) (X : Pin → V.Pt) (Y : V.Pt) (c : g.R) : Prop where
  rate : L.rate Y c
  le {Z e} : L.rate Z e → c + fid w X Y ≤ e + fid w X Z

namespace Best
variable {L : Tariff V} {w : Weights} {X X' : Pin → V.Pt} {Y Z : V.Pt} {c e : g.R}
variable (h : L.Best w X Y c)
include h

theorem gap (r : L.rate Z e) :
    c + fid w X Y + Y.d Z ^ 2/2 ≤ e + fid w X Z := by
  refine le_by_small (Y.d Z ^ 2/2) fun t p q => ?_
  obtain ⟨z,hz,u⟩ := L.seg h.rate r p.le q.le
  apply le_of_mul_le_mul_left _ p
  cash [h.le hz,fid_seg w X Y Z p.le q.le]

theorem unique (k : L.Best w X Z e) : Y = Z ∧ c = e := by
  have u := h.gap k.rate
  have v := k.le h.rate
  have : Y = Z := (Y.d_eq_zero Z).mp (by cash)
  subst Z; exact ⟨rfl,by cash⟩

theorem tr : Y.tr = w.E (fun i => (X i).tr) := by
  have u (a) : 0 ≤ a*(Y.tr - w.E (fun i => (X i).tr)) := by
    have b := h.gap (L.shift h.rate a)
    have m : Y.d (Y.shift a) ^ 2 = a^2 * V.mass := by flat Y; cash
    unfold fid at b
    simp only [Pt.d_shift_sq] at b
    atom_sum at b
    cash
  cash [u 1,u (-1)]

theorem d (k : L.Best w X' Z e) : Y.d Z ≤ w.E (fun i => (X i).d (X' i)) := by
  have u : fid w X' Y + fid w X Z ≤ fid w X Y + fid w X' Z +
      Y.d Z * w.E (fun i => (X i).d (X' i)) := by
    unfold fid; focus_sum; intro i; cash [Y.d_quad Z (X i) (X' i)]
  have v := k.gap h.rate
  rw [Z.d_comm Y] at v
  have nn : 0 ≤ w.E (fun i => (X i).d (X' i)) := by focus_sum; intro; cash
  cash [h.gap k.rate]

theorem mono (k : L.Best w X' Z e) (m : ∀ i, X i ≤ X' i) : Y ≤ Z := by
  obtain ⟨s,t,r,l,u⟩ := L.sort h.rate k.rate
  have v : fid w X (Y ⊓ Z) + fid w X' (Y ⊔ Z) ≤ fid w X Y + fid w X' Z := by
    unfold fid; focus_sum; intro i
    have b := Y.d_sort Z (X i) (X' i)
    rw [inf_eq_left.mpr (m i),sup_eq_right.mpr (m i)] at b
    cash
  rw [← inf_eq_left, eq_comm, ← Pt.d_eq_zero]
  cash [h.gap r,k.le l]

theorem shift (a : g.R) : L.Best w (fun i => (X i).shift a) (Y.shift a) c := by
  refine ⟨L.shift h.rate a,fun {Z e} r => ?_⟩
  rw [show Z = (Z.shift (-a)).shift a by simp]
  simpa only [fid,Pt.d_shift_shift] using h.le (L.shift r (-a))

end Best

theorem best_zero (L : Tariff V) (w : Weights) :
    L.Best w (fun _ => 0) 0 0 :=
  ⟨L.zero, fun r => by rw [fid_diag,Pt.d_self]; cash [L.nonneg r]⟩

end Tariff

/-- A three-input update with the standard stability properties. -/
structure Stable (w : Weights) (P : (Pin → V.Pt) → V.Pt) : Prop where
  zero : P (fun _ => 0) = 0
  tr (X) : (P X).tr = w.E (fun i => (X i).tr)
  mono {X Y : Pin → V.Pt} : (∀ i, X i ≤ Y i) → P X ≤ P Y
  d (X Y) : (P X).d (P Y) ≤ w.E (fun i => (X i).d (Y i))

namespace Stable
variable {w : Weights} {P : (Pin → V.Pt) → V.Pt}

theorem of_best {L : Tariff V} {c : (Pin → V.Pt) → g.R}
    (b : ∀ X, L.Best w X (P X) (c X)) : Stable w P :=
  ⟨((b _).unique (L.best_zero w)).1,fun _ => (b _).tr,
    (b _).mono (b _),fun _ _ => (b _).d (b _)⟩

variable (h : Stable w P) (X Y : Pin → V.Pt)
include h

private theorem shift_nn {a : Pin → g.R} (p : ∀ i, 0 ≤ a i) :
    P (fun i => (X i).shift (a i)) = (P X).shift (w.E a) := by
  let Y i := (X i).shift (a i)
  let m := V.mass.sqrt
  have mn : 0 ≤ m := V.mass.sqrt_props.1
  have mm : m^2 = V.mass :=
    V.mass.sqrt_props.2.trans (max_eq_left V.mass_nonneg)
  have b : (P X).d (P Y) ≤ w.E a * m := (h.d X Y).trans (by
    focus_sum; intro i
    apply (sq_le_sq₀ (Pt.d_nonneg ..) (mul_nonneg (p _) mn)).mp
    rw [mul_pow,mm]
    unfold Y
    flat (X i)
    cash)
  have t : (P Y).tr = (P X).tr + w.E a * V.mass := by
    rw [h.tr,h.tr]
    focus_sum; intro i; exact Pt.tr_shift ..
  have b₂ := pow_le_pow_left₀ (Pt.d_nonneg ..) b 2
  rw [mul_pow,mm] at b₂
  change P Y = _
  rw [eq_comm, ← Pt.d_eq_zero]
  cash -zeta [(P X).d_shift_sq (P Y) (w.E a)]

theorem shift_var (a : Pin → g.R) :
    P (fun i => (X i).shift (a i)) = (P X).shift (w.E a) := by
  let b i := |a i|
  have l := h.shift_nn (fun i => (X i).shift (a i))
    (show ∀ i, 0 ≤ b i from fun _ => abs_nonneg _)
  simp only [Pt.shift_shift] at l
  rw [h.shift_nn X (show ∀ i, 0 ≤ a i + b i from fun _ => by cash),
    show w.E (fun i => a i + b i) = w.E a + w.E b by atom_sum; rfl] at l
  simpa using congrArg (fun z => z.shift (-(w.E b))) l.symm

theorem shift (a : g.R) : P (fun i => (X i).shift a) = (P X).shift a := by
  rw [h.shift_var,Weights.E_const]

theorem const_var (a : Pin → g.R) : P (fun i => V.const (a i)) = V.const (w.E a) := by
  simpa [h.zero] using h.shift_var (fun _ => 0) a

theorem const (a : g.R) : P (fun _ => V.const a) = V.const a := by
  rw [h.const_var,Weights.E_const]

theorem box_var {a : Pin → g.R} (b : ∀ i, (X i).box (a i)) : (P X).box (w.E a) := by
  unfold Pt.box
  rw [show -w.E a = w.E (fun i => -a i) by atom_sum; rfl, ← h.const_var, ← h.const_var]
  exact ⟨h.mono fun _ => (b _).1,h.mono fun _ => (b _).2⟩

theorem box {a : g.R} (b : ∀ i, (X i).box a) : (P X).box a := by
  simpa [Weights.E_const] using h.box_var X b

theorem owe_var (a : Pin → g.R) :
    (P X).owe (P Y) (w.E a) ≤ w.E (fun i => (X i).owe (Y i) (a i)) := by
  refine (Pt.owe_bound _ _ (P (fun i => (X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _ => le_sup_left)
    (h.mono fun _ => le_sup_right)).trans ?_
  rw [h.tr,h.tr]
  focus_sum; intro; exact le_rfl

theorem owe (a : g.R) :
    (P X).owe (P Y) a ≤ w.E (fun i => (X i).owe (Y i) a) := by
  simpa [Weights.E_const] using h.owe_var X Y (fun _ => a)

theorem tail_var (a : Pin → g.R) :
    (P X).tail (P Y) (w.E a) ≤ w.E (fun i => (X i).tail (Y i) (a i)) := by
  exact (Pt.tail_bound _ _ (P (fun i => (X i).shift (a i) ⊔ Y i)) (by
    rw [← h.shift_var]; exact h.mono fun _ => le_sup_left)
    (h.mono fun _ => le_sup_right)).trans (h.d ..)

theorem tail (a : g.R) :
    (P X).tail (P Y) a ≤ w.E (fun i => (X i).tail (Y i) a) := by
  simpa [Weights.E_const] using h.tail_var X Y (fun _ => a)

theorem d₁ : (P X).d₁ (P Y) ≤ w.E (fun i => (X i).d₁ (Y i)) := by
  unfold Pt.d₁; atom_sum
  exact add_le_add (h.owe ..) (h.owe ..)

theorem norm : (P X).norm ≤ w.E (fun i => (X i).norm) := by
  simpa [h.zero] using h.d X (fun _ => 0)

end Stable
end OAI.NumberTheory.RankCircuits.Arena
