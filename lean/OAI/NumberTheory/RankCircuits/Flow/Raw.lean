module

public import OAI.NumberTheory.RankCircuits.Flow.Test
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Flow

structure Flow where
  V : Type
  weight : V → ℝ
  ports : Option V → Ports
  Desk : Type 1
  Sym : Desk → Type
  [inh (d) : Nonempty (Sym d)]
  [fin (d) : Finite (Sym d)]
  ht : Desk → ℝ
  /-- Cost on arbitrary finite lists of desks.
  Use `Ctx.Q` for a bundled interface. -/
  cost (v : Option V) (I : Type) [Fintype I] (d : I → Desk) (Ω : Type)
    (symbols : Ω ≃ ∀ i, Sym (d i))
    (starts : I → ℝ) (t : Test (ports v) Ω) : ℝ

namespace Flow

attribute [instance] inh fin

structure Ctx (F : Flow) where
  I : Type
  [fintype : Fintype I]
  desk : I → F.Desk
  Ω : Type
  symbols : Ω ≃ ∀ i, F.Sym (desk i)

attribute [instance] Ctx.fintype

variable {F : Flow}

namespace Ctx

variable (c c' : Ctx F)

instance : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance
instance : Finite c.Ω := Finite.of_equiv _ c.symbols.symm

def sym (i : c.I) (x : c.Ω) : F.Sym (c.desk i) := c.symbols x i

def Q (v) (s : c.I → ℝ) (t : Test (F.ports v) c.Ω) : ℝ :=
  F.cost v c.I c.desk c.Ω c.symbols s t

def ent {A : Type} (f : c.Ω → A) : ℝ :=
  c.Q none 0 (.exact 1 f)

def height : ℝ := ∑ i, F.ht (c.desk i)

/-- The exact symbols each available free at the respective starts. -/
def reveals {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

abbrev ofFamily {I : Type} [Fintype I] (d : I → F.Desk) : Ctx F where
  I := I
  desk := d
  Ω := ∀ i, F.Sym (d i)
  symbols := .refl _

abbrev single (d : F.Desk) : Ctx F where
  I := Unit
  desk := fun _ ↦ d
  Ω := F.Sym d
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

abbrev prod : Ctx F where
  I := c.I ⊕ c'.I
  desk := Sum.elim c.desk c'.desk
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i ↦ F.Sym (Sum.elim c.desk c'.desk i))).symm

abbrev pi {J : Type} [Fintype J] (d : J → Ctx F) : Ctx F where
  I := Σ j, (d j).I
  desk := fun i ↦ (d i.1).desk i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j ↦ (d j).symbols).trans
    (Equiv.piCurry (fun j i ↦ F.Sym ((d j).desk i))).symm

/-- Entropy of the former dominated by the latter, with arbitrary independent spectator. -/
def Dom {A : Type} (f : c.Ω → A) (c' : Ctx F) (g : c'.Ω → A) : Prop :=
  Set.range f ⊆ Set.range g ∧
  ∀ (z : Ctx F) {B : Type} (h : A → z.Ω → B),
    (c.prod z).ent (fun p ↦ h (f p.1) p.2) ≤
      (c'.prod z).ent (fun p ↦ h (g p.1) p.2)

end Ctx

def e (F : Flow) (d : F.Desk) : ℝ := (Ctx.single d).ent id

structure Packet (F : Flow) (A : Type) where
  desk : F.Desk
  signal : F.Sym desk → A
  inj : Function.Injective signal

/-- A finite selection of distinct places and their requested observation depths. -/
structure Request (F : Flow) where
  places : Finset F.V
  depth : F.V → ℝ
  ok : ∀ v ∈ places, 0 ≤ depth v

def Request.rebate (r : Request F) (c : Ctx F) {A : Type} (f : c.Ω → A) : ℝ :=
  ∑ v ∈ r.places, F.weight v *
    (r.depth v * c.ent f - c.Q (some v) 0 (.exact (r.depth v) f))

/-- The kernel and (possibly blocked) image guarantees of grading. -/
structure Grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) where
  I : Type
  [fintype : Fintype I]
  [inh : Nonempty I]
  k : Packet F (F.Sym d)
  y : Packet F (I → A)
  k_dom : (Ctx.single k.desk).Dom k.signal (Ctx.single d) id
  k_entropy : F.e k.desk = F.e d - (Ctx.single d).ent f
  k_trivial : (Ctx.single k.desk).ent (f ∘ k.signal) = 0
  y_dom : (Ctx.single y.desk).Dom y.signal
    (.ofFamily (fun _ : I ↦ d)) (fun w i ↦ f (w i))
  y_entropy : F.e y.desk = Fintype.card I * (Ctx.single d).ent f
  budget :
    F.ht k.desk + F.ht y.desk / (Fintype.card I : ℝ) + r.rebate (Ctx.single d) f ≤
    F.ht d + ε

attribute [instance] Grade.fintype Grade.inh

class Laws (F : Flow) : Prop where
  weight_nonneg (v) : 0 ≤ F.weight v
  ht_nonneg (d) : 0 ≤ F.ht d

  empty (c : Ctx F) (v s) : c.Q v s 0 = 0

  /-- Monotonicity and free recovery. See `Test.Can`. -/
  mono (c : Ctx F) (v s) {t u} :
    t ≤ u + c.reveals s → c.Q v s t ≤ c.Q v s u

  prod (c c' : Ctx F) (v s s') (t : Test (F.ports v) c.Ω) (t' : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst + t'.pull Prod.snd) =
    c.Q v s t + c'.Q v s' t'

  /-- Symmetry under reindexing the contexts. -/
  reindex (c c' : Ctx F) (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (v s') (t' : Test (F.ports v) c'.Ω) :
    c.Q v (s' ∘ a) (t'.pull b) = c'.Q v s' t'

  ready (c : Ctx F) (v) {s s'} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
    c.Q v s' t + ∑ i, (s' i - s i) * F.e (c.desk i)


  convex (c : Ctx F) (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (F.ports v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c.Q v (s x) (t + u.shift x))

  aligned (c : Ctx F) (v) (d : ℝ) (hd : 0 ≤ d) {A : Type} (f : c.Ω → A) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f

  size (c : Ctx F) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ Real.log (Nat.card (Set.range f))

class Good (F : Flow) : Prop extends Laws F where
  fresh (A : Type) [Nonempty A] [Finite A] :
    ∃ p : Packet F A, Function.Surjective p.signal ∧
      F.ht p.desk = 0 ∧ F.e p.desk = Real.log (Nat.card A)

  pack (c : Ctx F) {A : Type} (f : c.Ω → A) :
    ∃ p : Packet F A, (Ctx.single p.desk).Dom p.signal c f ∧
      F.e p.desk = c.ent f ∧ F.ht p.desk ≤ c.height

  grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) (h : 0 < ε) :
    Nonempty (Grade d f r ε)

end Flow
end OAI.NumberTheory.RankCircuits
