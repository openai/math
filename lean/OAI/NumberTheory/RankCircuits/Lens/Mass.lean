module
public import OAI.NumberTheory.RankCircuits.Lens.HWarm
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {s : Slot}

/-- Candidate interval mass, unbundled. -/
abbrev CellMass (G : Scale) := ℝˢ → ℝˢ → G.R

namespace CellMass

structure Upper (p : CellMass G) (s : Slot) (g : Scale) : Prop where
  legal : Legal p
  mod : ∀ {x y}, s.Cell x y → g.Mod (p x y).val
  nonneg : ∀ {x y}, s.Cell x y → 0 ≤ (p x y).val
  subadd : ∀ {x y z}, s.Cell x y → s.Cell y z →
    (p x z).val ≤ₐ[g.v] (p x y).val + (p y z).val

def Super (p : CellMass G) (s : Slot) (g : Scale) : Prop :=
  ∀ {x y z}, s.Cell x y → s.Cell y z →
    (p x y).val + (p y z).val ≤ₐ[g.v] (p x z).val

structure Mass (p : CellMass G) (s : Slot) (g : Scale) : Prop where
  legal : Legal p
  mod : ∀ {x y}, s.Cell x y → g.Mod (p x y).val
  nonneg : ∀ {x y}, s.Cell x y → 0 ≤ (p x y).val
  add : ∀ {x y z}, s.Cell x y → s.Cell y z →
    (p x y).val + (p y z).val =ₐ[g.v] (p x z).val

def Le (s : Slot) (g : Scale) (p q : CellMass G) : Prop :=
  ∀ {x y}, s.Cell x y → (p x y).val ≤ₐ[g.v] (q x y).val

variable {p q : CellMass G}

theorem Mass.super (h : p.Mass s g) : p.Super s g :=
  fun c d => by trop [h.add c d]

theorem Mass.upper (h : p.Mass s g) : p.Upper s g :=
  ⟨h.legal,h.mod,h.nonneg,fun c d => by trop [h.add c d]⟩

/-- An apparent factor y/x in comparing masses can be dropped. -/
theorem Upper.compare (h : p.Upper s g) (hs : s.Warm g G) (hq : q.Super s g)
    (cmp : ∀ {x y}, s.Cell x y → x * (p x y).val ≤ₐ[g.v] y * (q x y).val)
    (lq : Legal q := by legal) : Le s g p q := by
  intro a b c
  by_contra bad
  have m := h.mod c; have n := h.nonneg c
  let δ : G.R := min 1 ((p a b - q a b) / (1 + 2*p a b))
  have d1 : δ.val ≤ 1 := by dsimp [δ]; rtrop
  have d0 : 0 < δ.val := by dsimp [δ]; rtrop
  have dm : g.Mod δ.val⁻¹ := by dsimp [δ]; rtrop
  have de : δ * (1 + 2*p a b) ≤ p a b - q a b := by
    have : 0 ≤ p a b := by rtrop
    dsimp [δ]; cash only [this]

  have lp : Legal p := h.legal
  have := s.b_le
  have e : ((1-δ) * p a b - q a b).val ≤ₐ[g.v] 0 := by
    apply telescope_chunk (f := fun x y => (1-δ) * p x y - q x y)
      hs.2.le c.2.1 (by trop) (d := δ.val * s.a) (by trop) (by trop)
    · intro x y ax xy yb
      have c₁ : s.Cell a x := by trop
      have c₂ : s.Cell x y := by trop
      rtrop +ring only [h.subadd c₁ c₂, hq c₁ c₂,d0,d1,
        (1-δ.val) * ((p a y).val - ((p a x).val + (p x y).val))]
    · intro x y ax xy yb w
      have c₁ : s.Cell x y := by trop
      have e : y * (1-δ.val) * (p x y).val ≤ x * (p x y).val := by
        have : s.a ≤ y := by trop
        cash -zeta only [w,this,d0,h.nonneg c₁,δ.val * y]
      rtrop +ring only [e, cmp c₁, show 0 < y ∧ g.Mod y⁻¹ by trop,
        y * ((1-δ.val)*(p x y).val - (q x y).val)]
  rtrop +ring only [e,de,d0,n,dm,δ.val * (p a b).val]

def Same (s : Slot) (g : Scale) (p q : CellMass G) : Prop :=
  ∀ {x y}, s.Cell x y → (p x y).val =ₐ[g.v] (q x y).val

theorem same_iff : Same s g p q ↔ Le s g p q ∧ Le s g q p := by
  constructor
  · intro h; constructor <;> intro x y c <;> trop [h c]
  · rintro ⟨h,h'⟩ x y c; trop [h c,h' c]

/-- Pair of masses differing by reciprocal frequency. -/
structure Dual (s : Slot) (g : Scale) (μ ν : CellMass G) : Prop where
  mu : μ.Mass s g
  nu : ν.Mass s g
  lo : ∀ {x y}, s.Cell x y → x * (ν x y).val ≤ₐ[g.v] (μ x y).val
  hi : ∀ {x y}, s.Cell x y → (μ x y).val ≤ₐ[g.v] y * (ν x y).val

variable {μ ν μ' ν' : CellMass G}

theorem Dual.compare (h : Dual s g μ ν) (j : Dual s g μ' ν') (hs : s.Warm g G) :
    Le s g μ μ' ↔ Le s g ν ν' := by
  constructor
  · intro e
    exact h.nu.upper.compare hs j.nu.super
      (fun c => by trop [h.lo c,e c,j.hi c]) j.nu.legal
  intro e
  refine h.mu.upper.compare hs j.mu.super ?_ j.mu.legal
  intro x y c
  trop +ring [h.hi c,j.lo c,e c,s.b_le,
    x*((μ x y).val - y*(ν x y).val), y*(x*(ν' x y).val - (μ' x y).val),
    (x*y)*((ν x y).val - (ν' x y).val)]

theorem Dual.same (h : Dual s g μ ν) (j : Dual s g μ' ν') (hs : s.Warm g G) :
    Same s g μ μ' ↔ Same s g ν ν' := by
  rw [same_iff,same_iff,h.compare j hs,j.compare h hs]

theorem Mass.scale (h : p.Mass s g) {k : G.R} (k0 : 0 ≤ k) (m : g.Mod k.val) :
    Mass (fun x y => k * p x y) s g where
  legal := by have lp : Legal p := h.legal; legal
  mod := fun c => by rtrop [h.mod c]
  nonneg := fun c => by rtrop [h.nonneg c]
  add := by
    intro x y z c d
    rtrop +ring [h.add c d, k.val*((p x y).val + (p y z).val - (p x z).val)]

theorem Dual.scale (h : Dual s g μ ν) {k : G.R} (k0 : 0 ≤ k) (m : g.Mod k.val) :
    Dual s g (fun x y => k * μ x y) (fun x y => k * ν x y) where
  mu := h.mu.scale k0 m
  nu := h.nu.scale k0 m
  lo := by
    intro x y c; rtrop +ring [h.lo c,k.val * (x*(ν x y).val - (μ x y).val)]
  hi := by
    intro x y c; rtrop +ring [h.hi c,k.val * ((μ x y).val - y*(ν x y).val)]

end CellMass

theorem Slot.Warm.dual (hs : s.Warm g G) : CellMass.Dual s g
    (fun x y => G.res (s.muOn x y)) (fun x y => G.res (s.nuOn x y)) where
  mu := {
    legal := by
      change Legal (fun x y => G.res' (s.muOn x y) (by trop))
      legal
    mod := fun _ => by rtrop
    nonneg := by intro x y c; change 0 ≤ G.res (s.muOn x y); rtrop [s.muOn_nonneg c.2.1]
    add := by intro x y z c d; rtrop [s.muOn_add x y z]
  }
  nu := {
    legal := by
      change Legal (fun x y => G.res' (s.nuOn x y) (by trop))
      legal
    mod := fun _ => by rtrop
    nonneg := by intro x y c; change 0 ≤ G.res (s.nuOn x y); rtrop [s.nuOn_nonneg c.2.1]
    add := by intro x y z c d; rtrop [s.nuOn_add x y z]
  }
  lo := by
    intro x y c
    rtrop +ring [c.ratio,s.b_le,x*((G.res (s.nuOn x y)).val - s.nuOn x y)]
  hi := by
    intro x y c
    rtrop +ring [c.ratio,s.b_le,y*((G.res (s.nuOn x y)).val - s.nuOn x y)]

end OAI.NumberTheory.RankCircuits.Square
