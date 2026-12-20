/- Changed for OAI.NumberTheory.EllipticRank: sparse legality (Rich). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

def Convex (f : V.Pt → g.R) : Prop :=
  ∀ (X Y : V.Pt) {t : g.R}, 0 ≤ t → t ≤ 1 →
    f (X.seg Y t) ≤ (1-t)*f X + t*f Y

/-- Legal, convex, translation-invariant, submodular,
nonnegative, vanishing at zero. -/
structure Loss (V : A.Obj) where
  toFun : V.Pt → g.R
  legal_to : Legal toFun
  convex : Convex toFun
  shift (X a) : toFun (X.shift a) = toFun X
  sort (X Y) : toFun (X ⊓ Y) + toFun (X ⊔ Y) ≤ toFun X + toFun Y
  nonneg (X) : 0 ≤ toFun X
  zero : toFun 0 = 0
  penalty (J : NSA.Obj.{3}) (x : J → V.Pt) : Richly x → Penalty (fun j => toFun (x j))

namespace Loss

instance : CoeFun (Loss V) (fun _ => V.Pt → g.R) := ⟨toFun⟩

def space (A : Arena g) : Space :=
  (A.ptSpace.hom (Space.witness (internalSpace Dyn.{0}))).prod
    (gates (fun p : Σ v : A.Obj, Loss v => p.1) (penaltyClub g) (fun p x => p.2 x))

instance : Law (Loss V) (space A) where
  code L := (Law.code L.toFun, ⟨_,L⟩)
instance : AllLegal (Loss V) := ⟨fun L I => ⟨L.legal_to I,fun J _ _ => L.penalty J⟩⟩

attribute [simp] shift zero
attribute [rich_side, cash_rule rhs, trop_trigger toFun] nonneg

/-- Constructor to prove legality with `legal_intro`, `apply Loss.plot`,
`dsimp only` through the map, then often `rich`. -/
theorem plot {I : Probe} {v : I → A.Obj} {l : ∀ i, Loss (v i)}
    (pl : Plot (fun i => (l i).toFun))
    (pn : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (x : ∀ j, (v (u j)).Pt),
      Richly x → Penalty (fun j => l (u j) (x j))) : Plot l :=
  ⟨pl,by rintro J _ ⟨u,rfl⟩; exact pn J u⟩

@[rich] theorem penalty_toFun {I : NSA.Obj.{3}} {v : I → A.Obj} {l : ∀ i, Loss (v i)}
    (hv : Petit v) (hl : Petit l)
    {x : ∀ i, (v i).Pt} (hx : Richly x) : Penalty (fun i => l i (x i)) := by
  revert x hx
  small_hoist v l with P r u
  intro x
  exact (show Plot (fun p => l (r p)) by rich).2 I u (by is_internal) x

@[legal] theorem legal_toFun : Legal (@toFun _ A) := by
  legal_intro I v _hv f hf
  exact hf.1

@[ext] theorem ext {L M : Loss V} (h : ∀ X, L X = M X) : L = M := by
  cases L; cases M; congr; exact funext h

variable (L M : Loss V)

@[simp] theorem const (a : g.R) : L (V.const a) = 0 := by simpa using L.shift 0 a

theorem clip (X : V.Pt) (a : g.R) : L (X.clip a) ≤ L X := by
  have h := L.sort X (V.const (-a))
  have k := L.sort (X ⊔ V.const (-a)) (V.const a)
  rw [const] at h k
  unfold Pt.clip
  cash

theorem sort_shifted (X Y : V.Pt) (a : g.R) :
    L (X ⊓ Y.shift a) + L (X.shift (-a) ⊔ Y) ≤ L X + L Y := by
  rw [← L.shift (_ ⊔ _) a,show (X.shift (-a) ⊔ Y).shift a = X ⊔ Y.shift a by flat X Y; cash]
  simpa using L.sort X (Y.shift a)

/-! ## Operations -/

def nil (V : A.Obj) : Loss V :=
  ⟨fun _ => 0, by legal, fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ => le_rfl,
   fun _ => le_rfl, rfl, by rich⟩

def plus : Loss V where
  toFun X := L X + M X
  legal_to := by legal
  penalty := by rich
  convex X Y _ p q := by cash [L.convex X Y p q,M.convex X Y p q]
  shift _ _ := by simp
  sort X Y := by cash [L.sort X Y,M.sort X Y]
  nonneg _ := by cash
  zero := by simp

def scale (a : g.R) : Loss V where
  toFun X := max a 0 * L X
  legal_to := by legal
  penalty := by rich
  convex X Y _ p q := by cash [L.convex X Y p q]
  shift _ _ := by simp
  sort X Y := by cash [L.sort X Y]
  nonneg _ := by cash
  zero := by simp

instance : Zero (Loss V) := ⟨nil V⟩
instance : Add (Loss V) := ⟨plus⟩
instance : SMul g.R (Loss V) := ⟨fun a L => L.scale a⟩

@[simp] theorem zero_apply (X : V.Pt) : (0 : Loss V) X = 0 := rfl
@[simp] theorem add_apply (X : V.Pt) : (L+M) X = L X + M X := rfl
@[simp] theorem smul_apply (a : g.R) (X : V.Pt) : (a • L) X = max a 0 * L X := rfl

instance : AddCommMonoid (Loss V) where
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec

@[simp] theorem sum_apply {ι} (s : Finset ι) (f : ι → Loss V) (X : V.Pt) :
    (∑ i ∈ s, f i) X = ∑ i ∈ s, f i X := by
  classical induction s using Finset.induction_on <;> simp_all

@[legal] theorem legal_zero : Legal (fun v : A.Obj => (0 : Loss v)) := by
  change Legal (@nil _ A)
  legal_intro I v hv
  apply plot <;> dsimp only [nil] <;> rich
@[legal] theorem legal_add : Legal (fun (v : A.Obj) (l m : Loss v) => l + m) := by
  change Legal (@plus _ A)
  legal_intro I v hv l hl m hm
  apply plot <;> dsimp only [plus] <;> rich
@[legal] theorem legal_smul : Legal (fun (v : A.Obj) (a : g.R) (l : Loss v) => a • l) := by
  change Legal (fun (v : A.Obj) (a : g.R) (l : Loss v) => l.scale a)
  legal_intro I v hv a ha l hl
  apply plot <;> dsimp only [scale] <;> rich

variable {B : Arena g} {U : B.Obj}

def pull (i : U.Iso V) : Loss U where
  toFun X := L (i X)
  legal_to := by legal
  penalty := by rich
  convex _ _ _ p q := by dsimp only; rw [i.map_seg]; exact L.convex _ _ p q
  shift _ _ := by rw [i.map_shift,L.shift]
  sort _ _ := by rw [i.map_inf,i.map_sup]; exact L.sort ..
  nonneg _ := L.nonneg _
  zero := by simp

@[simp] theorem pull_apply (i : U.Iso V) (X) : L.pull i X = L (i X) := rfl

@[legal] theorem legal_pull :
    Legal (fun (v : A.Obj) (l : Loss v) (u : B.Obj) (i : u.Iso v) => l.pull i) := by
  legal_intro I v hv l hl u hu i hi
  apply plot <;> dsimp only [pull] <;> rich

/-- Positive-part displacement charge. Offset is clamped to ≤0. -/
def owe (i : V.Aut) (a : g.R) : Loss V where
  toFun X := (i X).owe X (min a 0)
  legal_to := by legal
  penalty := by rich
  convex _ _ _ p q := by dsimp only; rw [i.map_seg]; exact Pt.owe_seg _ _ _ _ _ p q
  shift _ _ := by rw [i.map_shift,Pt.owe_shift_shift]
  sort _ _ := by rw [i.map_inf,i.map_sup]; exact Pt.owe_sort ..
  nonneg _ := by cash
  zero := by simp only [i.map_zero,Pt.owe_self]; cash

@[simp] theorem owe_apply (i : V.Aut) (a) (X) : owe i a X = (i X).owe X (min a 0) := rfl

@[legal] theorem legal_owe : Legal (@owe _ A) := by
  legal_intro I v hv i hi a ha
  apply plot <;> dsimp only [owe] <;> rich

end Loss
end OAI.NumberTheory.RankCircuits.Arena
