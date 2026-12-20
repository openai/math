/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA
set_option synthInstance.maxSize 512

variable {g : Scale}

/-- Joint law of scores. Mass need not be one. A partial integral
`Stat s f` (scalar first) computes s=∫f(x,y). `AE` says what is true
almost everywhere. `Rep Z f` identifies Z (a point in the joint
apartment) with the random variable f(x,y). -/
structure Arena.Joint {P : Type 1} [Lattice P] [Add P] [SMul g.R P]
    (mass : g.R) (const : g.R → P) (pair : P → P → g.R) (X Y : P) where
  Rep : P → (g.R → g.R → g.R) → Prop
  Stat : g.R → (g.R → g.R → g.R) → Prop
  AE : (g.R → g.R → Prop) → Prop
  of_all {p} : (∀ x y, p x y) → AE p
  mp {p q} : AE p → AE (fun x y => p x y → q x y) → AE q
  rep_X : Rep X (fun x _ => x)
  rep_Y : Rep Y (fun _ y => y)
  rep_const (t) : Rep (const t) (fun _ _ => t)
  rep_inf {Z f U k} : Rep Z f → Rep U k → Rep (Z ⊓ U) (fun x y => min (f x y) (k x y))
  rep_sup {Z f U k} : Rep Z f → Rep U k → Rep (Z ⊔ U) (fun x y => max (f x y) (k x y))
  rep_add {Z f U k} : Rep Z f → Rep U k → Rep (Z + U) (fun x y => f x y + k x y)
  rep_smul (t) {Z f} : Rep Z f → Rep (t • Z) (fun x y => max t 0 * f x y)
  rep_le {Z f U k} : Rep Z f → Rep U k → (Z ≤ U ↔ AE (fun x y => f x y ≤ k x y))
  stat_pair {Z f U k} : Rep Z f → Rep U k → Stat (pair Z U) (fun x y => f x y * k x y)
  stat_mass : Stat mass (fun _ _ => 1)
  stat_add {a f b k} : Stat a f → Stat b k → Stat (a+b) (fun x y => f x y + k x y)
  stat_mul (a) {b k} : Stat b k → Stat (a*b) (fun x y => a * k x y)
  stat_le {a f b k} : Stat a f → Stat b k → AE (fun x y => f x y ≤ k x y) → a ≤ b
  strict {a f b k} : Stat a f → Stat b k → AE (fun x y => f x y ≤ k x y) →
    b ≤ a → AE (fun x y => f x y = k x y)

/-- Family of cones for filtration geometry. Besides joint laws:
the pairing is superadditive in one argument, and contracts
under sorting (i.e. sorted pairings have larger sum). -/
structure Arena (g : Scale) where
  Obj : Type 1
  Pt : Obj → Type 1
  objSpace : Space.{2}
  ptSpace : Space.{2}
  [lawObj : Law Obj objSpace]
  [lawPt : ∀ V, Law (Pt V) ptSpace]
  [allObj : AllLegal Obj]
  [allPt : ∀ V, AllLegal (Pt V)]
  [lattice : ∀ V, Lattice (Pt V)]
  [add : ∀ V, Add (Pt V)]
  [smul : ∀ V, SMul g.R (Pt V)]
  weight : Obj → g.R
  constant : ∀ V, g.R → Pt V
  pairing : ∀ {V}, Pt V → Pt V → g.R
  legal_weight : Legal weight
  legal_constant : Legal constant
  legal_pairing : Legal (@pairing)
  legal_sup : Legal (fun V (X Y : Pt V) => X ⊔ Y)
  legal_inf : Legal (fun V (X Y : Pt V) => X ⊓ Y)
  legal_add : Legal (fun V (X Y : Pt V) => X + Y)
  legal_smul : Legal (fun V (a : g.R) (X : Pt V) => a • X)
  joint_nonempty {V} (X Y : Pt V) :
    Nonempty (Arena.Joint (weight V) (constant V) pairing X Y)
  add_mono {V} {X Y Z U : Pt V} : X ≤ Y → Z ≤ U → X + Z ≤ Y + U
  superadd {V} (X Y Z : Pt V) :
    pairing X Z + pairing Y Z ≤ pairing (X + Y) Z
  sort_mono {V} (X Y Z U : Pt V) :
    pairing X Y + pairing Z U ≤
      pairing (X ⊓ Z) (Y ⊓ U) + pairing (X ⊔ Z) (Y ⊔ U)
  bounded {I : Probe} {V : I → Obj} {X : ∀ i, Pt (V i)} :
    Legal V → Legal X → ∃ b, 0 ≤ b ∧ ∀ i,
      constant _ (-b) ≤ X i ∧ X i ≤ constant _ b

  -- Large-domain plots for optimization.
  rSpace : RSpace.{1}
  [rLaw : ∀ V, RLaw (Pt V) rSpace]
  petit_ambient {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} :
    Richly x → Petit v
  rich_petit {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} :
    Petit v → Petit x → Richly x
  rich_add {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i + y i)
  rich_inf {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i ⊓ y i)
  rich_sup {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → Richly (fun i => x i ⊔ y i)
  rich_smul {I : NSA.Obj.{3}} {v : I → Obj} {x : ∀ i, Pt (v i)} {a : I → g.R} :
    Petit a → Richly x → Richly (fun i => a i • x i)
  twoway_pairing {I : NSA.Obj.{3}} {v : I → Obj} {x y : ∀ i, Pt (v i)} :
    Richly x → Richly y → TwoWay (fun i => pairing (x i) (y i))

namespace Arena

attribute [instance] rLaw
attribute [rich 100] rich_petit
attribute [rich] rich_inf rich_sup rich_add rich_smul twoway_pairing

attribute [instance] lawObj lawPt allObj allPt lattice add smul
attribute [legal] legal_sup legal_inf legal_add legal_smul

namespace Obj
export Arena (Pt)
variable {A : Arena g} (V : A.Obj)

def mass := A.weight V

def const (a : g.R) : V.Pt := A.constant V a

@[legal] theorem legal_mass : Legal (mass (A := A)) := A.legal_weight

@[legal] theorem legal_const : Legal (const (A := A)) := A.legal_constant

end Obj

namespace Pt

variable {A : Arena g} {V : A.Obj} (X Y : V.Pt)

instance : Zero V.Pt := ⟨V.const 0⟩
instance : Inhabited V.Pt := ⟨0⟩

def pair := A.pairing X Y
def tr := X.pair (V.const 1)

/-- Order range [−a,a]. -/
def box (a : g.R) : Prop := V.const (-a) ≤ X ∧ X ≤ V.const a

def shift (a : g.R) := X + V.const a

/-- [−b,b] (b upper bound; if negative, output b). -/
def clip (b : g.R) := (X ⊔ V.const (-b)) ⊓ V.const b

/-- Segment X→Y at t, parameter clamped. -/
def seg (t : g.R) := (1 - min (max t 0) 1) • X + min (max t 0) 1 • Y

def d := (X.pair X + Y.pair Y - 2 * X.pair Y).sqrt

def norm := X.d 0

def owe (a : g.R) := (X.shift a ⊔ Y).tr - Y.tr

def tail (a : g.R) := (X.shift a ⊔ Y).d Y

def d₁ := X.owe Y 0 + Y.owe X 0

@[legal] theorem legal_zero : Legal (fun V : A.Obj => (0 : V.Pt)) := by
  change Legal (fun V : A.Obj => V.const 0)
  legal

@[legal] theorem legal_pair : Legal (@pair _ A) := A.legal_pairing
@[legal] theorem legal_tr : Legal (@tr _ A) := by unfold tr; legal
@[legal] theorem legal_shift : Legal (@shift _ A) := by unfold shift; legal
@[legal] theorem legal_clip : Legal (@clip _ A) := by unfold clip; legal
@[legal] theorem legal_seg : Legal (@seg _ A) := by unfold seg; legal
@[legal] theorem legal_d : Legal (@d _ A) := by unfold d; legal
@[legal] theorem legal_norm : Legal (@norm _ A) := by unfold norm; legal
@[legal] theorem legal_owe : Legal (@owe _ A) := by unfold owe; legal
@[legal] theorem legal_tail : Legal (@tail _ A) := by unfold tail; legal
@[legal] theorem legal_d₁ : Legal (@d₁ _ A) := by unfold d₁; legal

theorem add_le_add_pt {X Y Z U : V.Pt} : X ≤ Y → Z ≤ U → X + Z ≤ Y + U := A.add_mono

theorem pair_superadd (Z : V.Pt) : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  A.superadd ..

theorem pair_sort (Z U : V.Pt) :
    X.pair Y + Z.pair U ≤ (X ⊓ Z).pair (Y ⊓ U) + (X ⊔ Z).pair (Y ⊔ U) :=
  A.sort_mono ..

theorem bounded {I : NSA.Obj} [Testable I] {v : I → A.Obj} {x : ∀ i, (v i).Pt}
    (lv : Legal v) (lx : Legal x) : ∃ b, 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨b,p,h⟩ := A.bounded (V := fun i => v (r i)) (X := fun i => x (r i)) (by legal) (by legal)
  exact ⟨b,p,fun i => by rw [← e i]; exact h _⟩

theorem exists_box : ∃ b, 0 ≤ b ∧ X.box b :=
  have : Testable (★(Unit)) := ⟨by standardize; infer_instance, 0, by standardize; simp⟩
  let ⟨b,p,h⟩ := bounded (v := fun _ : ★(Unit) => V) (x := fun _ => X) (by legal) (by legal)
  ⟨b,p,h ★(())⟩

abbrev Apt := Joint V.mass V.const pair X Y

def joint : Apt X Y := (A.joint_nonempty X Y).some

end Pt
end Arena
end OAI.NumberTheory.RankCircuits
