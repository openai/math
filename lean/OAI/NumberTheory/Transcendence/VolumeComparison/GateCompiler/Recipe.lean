module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.LocalMidpoint
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Primed
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GeodesicRecipe
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Augment
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Dilution
public import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Packets

/-!
# Recipe for wire baseline, padding, dilution, and finite approximation

For *p-adic Schanuel* §8 and *Arithmetic estimates* §13. Statement for a version
with some of the specific intermediate objects pinned down.
`SeedCompilation`: not only `Maker` but with extra information
on the same cable and plans. These are the results of
the local table, layout construction, sequential dilution,
and clip+mesh compilation here, up to harmless padding
to standardize sizes at the very end. In particular
the placements count, clipping width and mesh all work
uniformly, even as we vary dimensions, temperatures,
cloud model etc. within the specified format
(including radius hypotheses on scripts for cost estimates).

Besides this joint result, we record format, layouts and
semantic guarantees also before finite compilation,
simultaneously for all placements counts.

Credits as in `LocalMidpoint`, `Ration`, `Bake`, `Maker`. Also SortedPadding,
our sorted temperature filler for a list of endpoints, as needed
for the order guarantee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Presentation Circuit PeriodBounds Stencil

local infixr:35 " ◇ₛ " => Reg.prod

variable {ι : Type} {X Y : Reg ι} {G : Reg ι → Type} {B D : Reg ι}

/-! ## Bare layout -/

/-- Replace one leaf by midpoint instructions on
a layout, retaining the original leaf. -/
structure Course (G : Reg ι → Type) (X B : Reg ι) where
  original : Operand G G X
  bare : PairedExpression X B

def Course.first (D : Reg ι) (a : Course G X B) : Course G X (B ◇ₛ D) :=
  ⟨a.original, a.bare.append (.origin D)⟩

def Course.last (B : Reg ι) (a : Course G X D) : Course G X (B ◇ₛ D) :=
  ⟨a.original, a.bare.prepend (.origin B)⟩

abbrev MidpointTree (G : Reg ι → Type) (X B : Reg ι) := Rope ι (Course G X B)

def layoutEndpoints : MidpointTree G X B → List (Cable (X ◇ₛ B))
  | .leaf a => [a.bare.cable false, a.bare.cable true]
  | .seg _ x y => layoutEndpoints x ++ layoutEndpoints y

structure SeedPreparation (G : Reg ι → Type) (X : Reg ι) where
  B : Reg ι
  menu : MidpointTree G X B

structure JointLayout (G : Reg ι → Type) (X : Reg ι) where
  B : Reg ι
  menu : Bool → MidpointTree G X B

def SeedPreparation.seg (u : ι → unitInterval) (p q : SeedPreparation G X) : SeedPreparation G X where
  B := p.B ◇ₛ q.B
  menu := .seg u (p.menu.map (.first q.B)) (q.menu.map (.last p.B))

def SeedPreparation.pair (p q : SeedPreparation G X) : JointLayout G X where
  B := p.B ◇ₛ q.B
  menu := fun
    | false => p.menu.map (.first q.B)
    | true => q.menu.map (.last p.B)

/-- Layout recipe on one tree. cap for clamping
(an early-index convention). -/
def dish (L : ℕ) (cap : ℝ) : Rope ι (Operand G G X) → SeedPreparation G X
  | .leaf a =>
      let w := wafer L (a.seed.clamp cap)
      ⟨w.B, .leaf ⟨a, w.bite⟩⟩
  | .seg u x y => .seg u (dish L cap x) (dish L cap y)

open Seed.PrimeAux

def raw (d : EvaluationScale ι) (n : ℕ) (x : Bool → Seed G X) : JointLayout G X :=
  let p j := dish d.L (Seed.primeBound n * d.k) (tree (x j))
  (p false).pair (p true)

def JointLayout.layoutEndpoints (p : JointLayout G X) := BlockFormula.layoutEndpoints (p.menu false) ++ BlockFormula.layoutEndpoints (p.menu true)

/-! ## Filling -/

structure Pan (X B : Reg ι) where
  seat : Cable (X ◇ₛ B)
  tray : SortedPadding.Tray (X ◇ₛ B)

structure PaddedLayout (G : Reg ι → Type) (X : Reg ι) extends JointLayout G X where
  pan : Pan X B

def JointLayout.fill (p : JointLayout G X) (L : ℕ) (o : SortedPadding.Order ι) : PaddedLayout G X :=
  ⟨p, p.layoutEndpoints.headD (.O _), SortedPadding.pack L p.layoutEndpoints o⟩

def recipe (d : EvaluationScale ι) (n : ℕ) (x : Bool → Seed G X) : PaddedLayout G X :=
  let p := raw d n x
  p.fill d.L (SortedPadding.standard d.L p.layoutEndpoints)

def halfPad (b c : Cable X) : (l : List (SortedPadding.Slot X)) → Cable (SortedPadding.reg l)
  | [] => .O _
  | s :: l => (Cable.wire s.reg (fun i => (s.temp b i + s.temp c i) / 2)).tensor (halfPad b c l)

/-- Full auxiliary register. -/
abbrev Pan.A (f : Pan X B) := B ◇ₛ f.tray.F

def Pan.base (f : Pan X B) : Cable (X ◇ₛ f.A) :=
  (f.tray.whole f.seat).perm fun _ => Equiv.prodAssoc ..

namespace Course

def pad (f : Pan X B) (a : Course G X B) : SideExpression f.tray.F where
  cable v := f.tray.pad (a.bare.cable v)
  spectator C := (halfPad (a.bare.cable false) (a.bare.cable true) f.tray.slots).eval C

/-- Pair of filled endpoints. -/
def bite (f : Pan X B) (a : Course G X B) : PairedExpression X f.A :=
  a.bare.append (a.pad f)

def perm (f : Pan X B) (a : Course G X B) (v : Bool) (i : ι) : Equiv.Perm (X i × f.A i) :=
  (Equiv.prodAssoc ..).symm.trans <|
    (f.tray.gate f.seat (a.bare.cable v) i).trans (Equiv.prodAssoc ..)

def pair (f : Pan X B) (a : Course G X B) (v : Bool) : Script G (X ◇ₛ f.A) :=
  .seq (.perm (a.perm f v)) (a.original.finalGate.tensor (.ident f.A))

end Course

/-! ## Dilution -/

def serve (f : Pan X B) (m : ℕ) (a : Course G X B) := (dilutePair (a.pair f) m).expand

abbrev Pan.Z (f : Pan X B) (m : ℕ) := seats f.A m

def Pan.baseline (f : Pan X B) (m : ℕ) : Cable (X ◇ₛ f.Z m) :=
  table f.base m

def orders (f : Pan X B) (m : ℕ) (c : MidpointTree G X B) : Rope ι (Script G (X ◇ₛ f.Z m)) :=
  c.bind (serve f m)

def tasting [OperatorBounds] (C : PriceSystem ι) (τ : Program C.mood G) (b : Cable Y)
    (p : Bool → Script G Y) :=
  chord (endpoint C τ b (p false)) (endpoint C τ b (p true)) halfTime

structure Budget where
  lay : ℕ
  serve : ℕ → ℕ

section

variable [OperatorBounds] (C : PriceSystem ι) (τ : Program C.mood G)

structure Diluted (f : Pan X B) (m : ℕ) (a : Course G X B)
    (x : Hall C (X.safe C.mood)) (y : Hall C (f.A.safe C.mood)) : Prop where
  place (j : Fin (m+1)) :
    tasting C τ (f.baseline m) (fun v => BlockFormula.place (a.pair f v) m j)
      = x ⊠ occupy y m j
  scaled :
    (serve f m a).read C.U (endpoint C τ (f.baseline m))
      = x ⊠ column (chord (hallO C _) y (part m)) m
  error :
    dist ((serve f m a).read C.U (endpoint C τ (f.baseline m))) (x ⊠ hallO C _) =
      dist y (hallO C _) / √(m+1:ℝ)

/-- One leaf, even before final gate. -/
structure Midpoint (a : Operand G G X) (p : PairedExpression X B) : Prop where
  mid : p.Holds (a.seed.eval C τ)
  gated :
    let z v := (a.finalGate.tensor (.ident B)).play C τ ((p.cable v).eval C)
    chord (z false) (z true) halfTime = a.eval C τ τ ⊠ p.spectator C

structure MidpointBounds (f : Pan X B) (a : Course G X B) (K : ℝ) : Prop where
  centered : Circuit.Balanced (hallO C _) ((a.bite f).spectator C)
  price : dist ((a.bite f).spectator C) (hallO C _) ≤ K
  bare : Midpoint C τ a.original a.bare
  pad : (a.pad f).Holds C
  align (v : Bool) : run (AdmissibleGate.perm (a.perm f v)) (f.base.eval C) =
      ((a.bite f).cable v).eval C
  mid : (a.bite f).Holds (a.original.seed.eval C τ)
  after_gate : tasting C τ f.base (a.pair f) =
      a.original.eval C τ τ ⊠ (a.bite f).spectator C
  diluted (m : ℕ) : Diluted C τ f m a (a.original.eval C τ τ) ((a.bite f).spectator C)

end

structure PerLeaf (d : EvaluationScale ι) (n : ℕ) (l : List (Σ X, G X))
    (f : Pan X B) (K : ℝ) (a : Course G X B) : Prop where
  bid : d.Bid (Seed.primeBound n) a.original
  stock : a.original.seed.Stock
  gates : a.original.finalGate.gates ⊆ l
  tally [OperatorBounds] : ∃ r : Ultrafilter ι → ℝ, ∀ C : PriceSystem ι,
    d.Trial C → dist ((a.bite f).spectator C) (hallO C _) ^ 2 = r C.U
  midpointBounds [OperatorBounds] (C : PriceSystem ι) : d.Trial C → ∀ τ, MidpointBounds C τ f a K

structure InOrder (d : EvaluationScale ι) (n : ℕ) (b : Budget) (x : Seed G X)
    (f : Pan X B) (c : MidpointTree G X B) : Prop where
  matches_tree : c.map Course.original = tree x
  leaves : c.All (PerLeaf d n x.gates f (b.lay*d.R))
  depth (m : ℕ) : (orders f m c).depth ≤ b.serve m
  pays (m : ℕ) : (orders f m c).All fun s => s.depth ≤ b.serve m ∧ s.gates ⊆ x.gates
  error [OperatorBounds] (C : PriceSystem ι) : d.Trial C → ∀ τ m,
    dist ((orders f m c).read C.U (endpoint C τ (f.baseline m)))
      (x.eval C τ ⊠ hallO C _) ≤ b.lay * d.R / √(m+1:ℝ)

structure LayoutBounds (d : EvaluationScale ι) (n : ℕ) (b : Budget) (x : Bool → Seed G X)
    (p : PaddedLayout G X) : Prop where
  count : p.layoutEndpoints.length ≤ b.lay
  whole : ∀ e ∈ p.layoutEndpoints, d.Stage b.lay (p.pan.tray.whole e)
  lay : d.Stage b.lay p.pan.base
  powered (m : ℕ) : Powered d.L (p.pan.Z m)
  stage (m : ℕ) : d.Stage (b.serve m) (p.pan.baseline m)
  ordered (i : Bool) : InOrder d n b (x i) p.pan (p.menu i)

/-- Guarantees before clipping/mesh. -/
structure Service (n : ℕ) (b : Budget) : Prop where
  good {ι : Type} {G : Reg ι → Type} {X : Reg ι}
    (d : EvaluationScale ι) (x : Bool → Seed G X) (h : ∀ i, d.InputBounds n (x i)) :
    LayoutBounds d n b x (recipe d n x)
  div {ι : Type} {G : Reg ι → Type} {X : Reg ι}
    (d : EvaluationScale ι) (x : Bool → Seed G X) (h : ∀ i, d.InputBounds n (x i)) (m : ℕ) :
    DivPow ((recipe d n x).pan.Z m) X

/-- Also the table and the service even with a prescribed multiset
meeting the SortedPadding criteria. -/
structure Flexible (n t : ℕ) (b : ℕ → Budget) : Prop where
  more {ι : Type} {G : Reg ι → Type} {X : Reg ι}
    (d : EvaluationScale ι) (x : Bool → Seed G X) (h : ∀ i, d.InputBounds n (x i)) :
    let p := raw d n x
    SortedPadding.Table d t p.layoutEndpoints ∧
    ∀ r o, SortedPadding.Open d r p.layoutEndpoints o → LayoutBounds d n (b r) x (p.fill d.L o)

/-! ## Mesh -/

structure MeshPlanBounds (d : EvaluationScale ι) (n : ℕ) {ε : ℝ} {w : ℕ} (r : MeshScale (ε/2) w)
    (x : Seed G X) (base : Cable Y) (t : Rope ι (Script G Y)) (p : Plan G Y) : Prop where
  padded : Padded (.ident Y) (w*d.R)
    (clippedMesh (.ident Y) (w*d.R) r.n (r.pitch*d.R) t) p
  same [OperatorBounds] (C : PriceSystem ι) (τ) :
    planEval C τ base p =
      planEval C τ base (clippedMesh (.ident Y) (w*d.R) r.n (r.pitch*d.R) t)
  cost [OperatorBounds] (C : PriceSystem ι) : d.Trial C → ∀ τ, x.All (Earnings C τ (n*d.R)) →
    (t.All fun a =>
      let y := endpoint C τ base a
      dist y (clip y (base.eval C) (w*d.R)) ≤ r.pitch*d.R) ∧
    dist (planEval C τ base p) (t.read C.U (endpoint C τ base)) ≤ ε/2*d.R

inductive Result (d : EvaluationScale ι) (n m : ℕ) {ε : ℝ} {w : ℕ} (r : MeshScale (ε/2) w)
    (x : Bool → Seed G X) (p : PaddedLayout G X) :
    {Z : Reg ι} → Cable (X ◇ₛ Z) → (Bool → Plan G (X ◇ₛ Z)) → Prop
  | of_meshPlan (plans : Bool → Plan G (X ◇ₛ p.pan.Z m))
      (h : ∀ i, MeshPlanBounds d n r (x i) (p.pan.baseline m)
        (orders p.pan m (p.menu i)) (plans i)) :
      Result d n m r x p (p.pan.baseline m) plans

structure MeshCompiler (n : ℕ) (b : Budget) (ε : ℝ) where
  m : ℕ
  enough : b.lay / √(m+1:ℝ) ≤ ε/2
  maker : PaddedCompiler n ε
  ruler : MeshScale (ε/2) maker.w
  guarantee {ι : Type} {G : Reg ι → Type} {X : Reg ι}
    (d : EvaluationScale ι) (x : Bool → Seed G X)
    {Z : Reg ι} (base : Cable (X ◇ₛ Z)) (plans : Bool → Plan G (X ◇ₛ Z)) :
    maker.test d x base plans → Result d n m ruler x (recipe d n x) base plans

/-- Reading the mesh recipe: playing its last clip. -/
structure MeshEvaluation (α W : Type 1) [Lattice W] [Book W]
    (U : Ultrafilter ι) (z : α → W) (o : α) (w : ℝ) (n : ℕ) (δ : ℝ) : Prop where
  clip_leaf (a : α) :
    (clippedMesh o w n δ (.leaf a)).play U z = clip (z a) (z o) w
  clip_seg (u : ι → unitInterval) (x y : Rope ι α) :
    (clippedMesh o w n δ (.seg u x y)).play U z =
      clip (mesh n δ ((clippedMesh o w n δ x).play U z) ((clippedMesh o w n δ y).play U z)
        (Filter.limUnder U u)) (z o) w

/-- Full recipe theorem, including augmented makers with pinned
recipe, also the local reading rules. -/
structure SeedCompilation : Prop where
  available (n : ℕ) :
    ∃ b, Service n b ∧ ∀ ε : ℝ, 0 < ε → Nonempty (MeshCompiler n b ε)
  caddy : SortedPadding.Claim
  flexible (n : ℕ) : ∃ t b, Flexible n t b
  bare {ι : Type} {G : Reg ι → Type} {X : Reg ι}
    (d : EvaluationScale ι) (n : ℕ) (a : Operand G G X)
    (h : d.Bid n a) (g : a.seed.Stock)
    [OperatorBounds] (C : PriceSystem ι) (T : d.Trial C) (τ) :
    Midpoint C τ a (wafer d.L (a.seed.clamp (n*d.k))).bite
  all_layoutEndpoints {ι : Type} {G : Reg ι → Type} {X B : Reg ι}
    (c : MidpointTree G X B) (P : Cable (X ◇ₛ B) → Prop) :
    (∀ b ∈ layoutEndpoints c, P b) ↔ (c.All fun a => ∀ v, P (a.bare.cable v))
  midpoint_rules {ι : Type} [OperatorBounds] (C : PriceSystem ι) : Pieces C
  mesh_rules {ι : Type} {α W : Type 1} [Lattice W] [Book W]
    (U : Ultrafilter ι) (z : α → W) (o : α) {w : ℝ} (n : ℕ) {δ : ℝ} :
    0 ≤ w → 0 ≤ δ → MeshEvaluation α W U z o w n δ

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
