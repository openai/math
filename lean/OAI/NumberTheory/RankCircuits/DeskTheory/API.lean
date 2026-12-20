module

public import OAI.NumberTheory.RankCircuits.Flow.Raw
public import OAI.NumberTheory.RankCircuits.Flow.TestLemmas
public import OAI.NumberTheory.RankCircuits.WTag
public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}

abbrev plain : Ports where
  Label := PEmpty
  Val := fun _ ↦ Unit

/-- Which probes are available at this place. -/
@[reducible] def ports (S : Scene) : Option (FinPlace K) → Ports
  | none => plain
  | some v => {
      Label := WLabel S
      Val := fun _ ↦ Ainf v.1
    }

/-- Exact read tests. -/
abbrev Exact := Test plain

/-- Archimedean read tests for the coupon mechanism. -/
abbrev Ticket (K α : Type) [Field K] := Arch K → Exact α

/-- Place weight. -/
def wt (K : Type) [Field K] [NumberField K] : ℝ := (Module.finrank ℚ K : ℝ)⁻¹


/-- Data of a pressure flow. -/
structure Setup (K : Type) [Field K] [NumberField K] (S : Scene) where
  carrier : Type → Type 1
  finite {α} (x : carrier α) : Finite α
  nonempty {α} (x : carrier α) : Nonempty α
  liquid {α} : carrier α → Ticket K α → ℝ
  cost (v : Option (FinPlace K))
    (I : Type) [Fintype I] (α : I → Type) (x : ∀ i, carrier (α i))
    (Ω : Type) (e : Ω ≃ ∀ i, α i)
    (s : I → ℝ) (t : Test (ports S v) Ω) : ℝ
  ray {α} : carrier α → S.Site → Prop
  world {α} : carrier α → (v : FinPlace K) → World S v.1 α

def Desk (P : Setup K S) (α : Type) := P.carrier α

variable {P : Setup K S} {α β γ A B : Type}

namespace Desk

variable (x : Desk P α)

lemma finite : Desk P α → Finite α := P.finite

lemma nonempty : Desk P α → Nonempty α := P.nonempty

/-- Ticket price. -/
def liquid : Ticket K α → ℝ := P.liquid x
/-- Height. -/
def ht := x.liquid 0

def world (v : FinPlace K) : World S v.1 α := P.world x v

/-- All-place persistence. -/
def Carries (f : α → A) (y : Desk P β) (g : β → A) : Prop :=
  ∀ v, (x.world v).Carries f (y.world v) g

end Desk

/-- Flow presentation: bundles desks with alphabet. -/
abbrev Setup.flow (P : Setup K S) : Flow where
  V := FinPlace K
  weight _ := wt K
  ports := ports S
  Desk := (α : Type) × Desk P α
  Sym := Sigma.fst
  inh d := d.2.nonempty
  fin d := d.2.finite
  ht d := d.2.ht
  cost v I _ d := P.cost v I (fun i => (d i).1) (fun i => (d i).2)

namespace Desk

variable (x : Desk P α)

abbrev bundle : P.flow.Desk := ⟨α, x⟩

abbrev ctx : Ctx P.flow := .single x.bundle

/-- Entropy on signals. -/
abbrev H (f : α → A) := x.ctx.ent f

/-- Entropy on the entire symbol. -/
abbrev e := x.H id

/-- Entropy domination, with independent spectators. -/
abbrev Dom (f : α → A) (y : Desk P β) (g : β → A) : Prop :=
  x.ctx.Dom f y.ctx g

end Desk

/-- Regard a plain read as a read in the possibly richer language. -/
def widenRead {J : Ports} : Read plain α → Read J α
  | ⟨d, .exact _, f⟩ => .exact d f
  | ⟨_, .probe p, _⟩ => p.elim

def widen {J : Ports} : Exact α →+ Test J α where
  toFun t := t.reads.map widenRead
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

@[simp]
lemma widen_exact {J : Ports} (d : ℝ) (f : α → A) :
    widen (Test.exact d f) = (Test.exact d f : Test J α) := rfl

/-! ## Probe soundness -/

/-- Probe label for a band. -/
abbrev bandLabel (F : Frame S) (b : Band) (k : ℕ) : WLabel S where
  F := F
  U := F.slab b
  cell := F.slab_cell b
  pos := ⟨b.a, b.b, b.pos, subset_rfl⟩
  k := k

/-- One world attesting to the price rules. `t` is the test installed;
`h` is an anchor no higher than all starts. -/
structure Sound (c : Ctx P.flow) (v : FinPlace K) (s : c.I → ℝ)
    (t : Test (ports S (some v)) c.Ω) (h : ℝ) (w : World S v.1 c.Ω) : Prop where
  forward : w.Forward
  carry (i) : ((c.desk i).2.world v).Carries id w (c.sym i)
  exact {d : ℝ} {A : Type} {f : c.Ω → A} :
    Read.exact d f ∈ t + c.reveals s →
      ∀ (g : A → Ainf v.1) (l : WLabel S), w.Hit l 0 (d-h) (g ∘ f)
  probe {d l f} : Read.probe d l f ∈ t → w.Hit l 0 (d-h) f
  /-- Increment bound, also in any context of additional tests (same-world criterion). -/
  add_probe (u : Test (ports S (some v)) c.Ω)
    (d : ℝ) (l : WLabel S) (f : c.Ω → Ainf v.1)
    (a b : ℝ) (m : ℕ) (hm : m ≤ l.k) (hab : ∀ q ∈ l.U, 0 ≤ a + q.fst * b) :
    w.Hit {l with k := m} 0 (d-h) f →
    w.Hit l (-a) (d-h-b) f →
      c.Q (some v) s (t+u+Test.probe d l f) ≤
        c.Q (some v) s (t+u) +
        ((l.k-m:ℕ) : ℝ) * (l.F.mass l.U * a + l.F.moment l.U * b)
  add_digit (u : Test (ports S (some v)) c.Ω)
    (d : ℝ) (F : Frame S) (b : Band) (k : ℕ) (f : c.Ω → ℤ) :
    b.a * (v.1.val:ℝ) = b.b →
    h ≤ d →
    w.Hit (bandLabel F b k) 0 (d-h) (fun x => (f x : Ainf v.1)) →
      c.Q (some v) s
        (t+u+Test.exact d (fun x => (f x : ZMod (v.1.val ^ k)))) ≤ c.Q (some v) s (t+u)

/-- The probe price axioms and cold asymptotic rule. -/
class Probing (P : Setup K S) : Prop where
  sound (c : Ctx P.flow) (v : FinPlace K) (s) (t) (h) :
    (∀ i, h ≤ s i) → ∃ w, Sound c v s t h w
  single {α : Type} (x : Desk P α) (v : FinPlace K) :
    Sound x.ctx v 0 0 0 (x.world v)
  quiet {α : Type} (x : Desk P α) (v : FinPlace K) :
    (x.world v).Quiet id → x.e = 0
  cold (c : Ctx P.flow) (v : FinPlace K) (s : c.I → ℝ) (t : Exact c.Ω) :
    Tendsto (fun r : ℝ =>
      c.Q (some v) (r • s) (widen (t.retime (r * ·))) / r)
      atTop (𝓝 (c.Q none s t))
  scale (c : Ctx P.flow) (s : c.I → ℝ) (t : Exact c.Ω) {r : ℝ} (hr : 0 ≤ r) :
    c.Q none (r • s) (t.retime (r * ·)) = r * c.Q none s t

/-! ## Reveal and price grades -/

/-- Vanishing on the positive side, on a particular signal. -/
def Desk.Vanish (x : Desk P α) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

/-- A kernel desk `k` and an assigned packet price `r`. -/
structure Kernel (x : Desk P α) (f : α → A) (k : Desk P α) (r : ℝ) : Prop where
  dom : k.Dom id x id
  carry : x.Carries id k id
  e : k.e = x.e - x.H f
  trivial : k.H f = 0
  vanish : k.Vanish f
  nonneg : 0 ≤ r
  subgradient (d : ℝ) (hd : 0 ≤ d) (t : Exact α) :
    d * x.H f + k.ctx.Q none 0 t ≤ x.ctx.Q none 0 (t + Test.exact d f)
  budget (t : Ticket K α) (d : Arch K → ℝ) (hd : ∀ w, 0 ≤ d w) (a : Request P.flow) :
    k.liquid t + r + a.rebate x.ctx f + wt K * (∑ w, d w * x.H f) ≤
      x.liquid (fun w => t w + Test.exact (d w) f)

/-- Attaining the assigned packet price to within ε. -/
structure Block (x : Desk P α) (f : α → A) (r ε : ℝ) where
  I : Type
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  y : Desk P (I → Set.range f)
  carry (i : I) : x.Carries f y (fun z => z i)
  dom : y.ctx.Dom id
    (.ofFamily (fun _ : I => x.bundle))
    (fun z i => Set.rangeFactorization f (z i))
  e : y.e = Fintype.card I * x.H f
  ht : y.ht ≤ Fintype.card I * (r + ε)

attribute [instance] Block.fintype Block.nonempty

/-- An unblocked packet. -/
structure Image (x : Desk P α) (f : α → A) (y : Desk P (Set.range f)) : Prop where
  carry : x.Carries f y Subtype.val
  dom : y.Dom Subtype.val x f
  e : y.e = x.H f
  ht : y.ht ≤ x.ht

/-- Fusion of a family of desks at their ports. -/
structure Merge (c : Ctx P.flow) (x : Desk P c.Ω) : Prop where
  carry (i) : (c.desk i).2.Carries id x (c.sym i)
  H {A : Type} (f : c.Ω → A) : x.H f = c.ent f
  joint (z : Ctx P.flow) (v : Option (FinPlace K)) (d : ℝ) (s : z.I → ℝ)
    (t : Test (ports S v) (c.Ω × z.Ω)) :
    (x.ctx.prod z).Q v (Sum.elim (fun _ => d) s) t =
      (c.prod z).Q v (Sum.elim (fun _ => d) s) t
  liquid (t : ∀ i, Ticket K (c.desk i).1) :
    x.liquid (fun w => ∑ i, (t i w).pull (c.sym i)) ≤
      ∑ i, (c.desk i).2.liquid (t i)

/-- Grades, merges, and coupon laws. -/
class Grading (P : Setup K S) : Prop where
  [laws : Flow.Laws P.flow]
  fresh (α : Type) [Nonempty α] [Finite α] :
    ∃ x : Desk P α, x.e = Real.log (Nat.card α) ∧ x.ht = 0
  liquid {α : Type} (x : Desk P α) {t u : Ticket K α} :
    (∀ w, t w ≤ u w + Test.exact 0 id) → x.liquid t ≤ x.liquid u
  merge (c : Ctx P.flow) : ∃ x, Merge c x
  image {α A : Type} (x : Desk P α) (f : α → A) : ∃ y, Image x f y
  reveal {α A : Type} (x : Desk P α) (f : α → A) :
    ∃ k r, Kernel x f k r ∧ ∀ ε > 0, Nonempty (Block x f r ε)

attribute [instance] Grading.laws

/-! ## Angular -/

/-- Wall support on the spectrum of a signal. `strict` separation is uniform.
We include cells near zero horizontal. -/
def Desk.Wall (x : Desk P α) (F : Frame S) (n : F.M) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (U : Set F.M), IsCell U → HBd U →
    (∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫) →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

/-- Single flank cost fraction. -/
def flankFee (F : Frame S) (n : F.M) := (1 + n.fst / ‖n‖) / 2

/-- Sensorless continuation with one flank. -/
structure Flank (x : Desk P α) (F : Frame S) (n : F.M)
    (f : α → A) (y : Desk P α) : Prop where
  dom : y.Dom id x id
  carry : x.Carries id y id
  liquid (t) : y.liquid t ≤ x.liquid t
  wall : y.Wall F n f
  loss : x.e - y.e ≤ flankFee F n * Config.rangeLog f

/-- Chamber of momenta. -/
def chamber (F : Frame S) (N : Finset F.M) : Set F.M :=
  {q | 0 < q.fst ∧ ∀ n ∈ N, ⟪n,q⟫ < 0}

def chamberWeight (F : Frame S) (N : Finset F.M) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ q in chamber F N, q.fst ∂(ProbabilityTheory.stdGaussian F.M)

/-- A certified ray. Only used for the common-wall entropy bound. -/
def Desk.Ray (x : Desk P α) (p : S.Site) : Prop := P.ray x p

/-- Stronger wall support off zero horizontal, even for cells coming
arbitrarily close to the wall. -/
def Desk.Confinement (x : Desk P α) (F : Frame S) (n : F.M) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (U : Set F.M), IsCell U → PosBand U →
    (∀ q ∈ U, 0 ≤ ⟪n,q⟫) →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

structure Chamber (x : Desk P α) (F : Frame S) (N : Finset F.M) : Prop where
  ht : x.ht = 0
  e : x.e = chamberWeight F N * Real.log (Nat.card α)
  ray : ∀ n ∈ N, x.Ray (F.site n)
  wall : ∀ n ∈ N, x.Confinement F n id

class Angular (P : Setup K S) : Prop where
  flank {α A : Type} (x : Desk P α) (F : Frame S) (n : F.M)
    (hn : n ≠ 0) (f : α → A) : ∃ y, Flank x F n f y
  scale_ray {α : Type} (x : Desk P α) {p} {t : ℝ} (ht : 0 < t) :
    x.Ray p → x.Ray (t • p)
  chamber (α : Type) [Nonempty α] [Finite α] (F : Frame S)
    (N : Finset F.M) (hn : 0 ∉ N) :
    ∃ x : Desk P α, Chamber x F N
  common (c : Ctx P.flow) (F : Frame S) (N : Finset F.M) (hn : 0 ∉ N)
    (h : ∀ i, ∀ n ∈ N, (c.desk i).2.Ray (F.site n)) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ chamberWeight F N * Config.rangeLog f

/-! ## Sensor actions -/

/-- Simple tag on a radial band, at every finite place. -/
def Desk.Tag (x : Desk P α) (b : Band) (f : α → 𝓞 K) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (j : Band), j.Inside b →
    (x.world v).Tag F (F.slab j) v.2 1 f

/-- Uniform joint reductions at one prime; maps `z` witness that the
reductions land in the prime field. -/
def Spread {I : Type} (v : FinPlace K) (f : I → α → 𝓞 K) : Prop :=
  ∃ z : α → I → ZMod v.1.val,
    (∀ i x, ‖v.2 (f i x) - (z x i).val‖ < 1) ∧
    ∀ a b, Nat.card {x // z x = a} = Nat.card {x // z x = b}

/-- A marker output. The estimate applies for cues with `σ`-dependent target types. -/
structure Marker {I : Type} [Fintype I] (x : Desk P α) (b : I → Band)
    (f : I → α → 𝓞 K) : Prop where
  tag (i) : x.Tag (b i) (f i)
  e : x.e = Real.log (Nat.card α) - ∑ i, (b i).ell
  liquid {U : Arch K → Type} (r : ∀ σ, α → U σ) (d : Arch K → ℝ) (hd : ∀ σ, 0 < d σ)
    (c : ∀ σ, Config.Cert b f (r σ) σ (d σ)) :
    x.liquid (fun σ => Test.exact (d σ) (r σ)) ≤
      wt K * ∑ σ, (d σ * Config.rangeLog (r σ) + (c σ).bound)

/-- A slightly larger band. -/
def expand (b : Band) (k : ℝ) (hk : 1 < k) : Band where
  a := b.a / k
  b := b.b * k
  pos := div_pos b.pos (lt_trans zero_lt_one hk)
  lt := lt_trans (div_lt_self b.pos hk) (b.lt.trans (lt_mul_of_one_lt_right b.pos' hk))

/-- Cost per reward distance in the valuation estimate. -/
def factor (b : Band) (k : ℝ) := b.b + (b.b - b.a)/2/(k-1)

/-- Norm on one projected radial piece, ghost 0 (we spell out the frame). -/
def radialNorm (x : Desk P α) (v : FinPlace K) (F : Frame S) (j : Band)
    (f : α → 𝓞 K) : ℝ :=
  ‖(x.world v).M.act.e F (F.slab j) ((x.world v).x.val fun a => v.2 (f a))‖

/-- Admissible sensor reward at this place. -/
def Reward (x : Desk P α) (b : Band) (f : α → 𝓞 K) (v : FinPlace K) (r : ℝ) : Prop :=
  r = 0 ∨ 0 < r ∧ ∃ (k : ℝ) (hk : 1 < k) (F : Frame S),
    radialNorm x v F (expand b k hk) f ≤ Real.exp (-(factor b k * r))

/-- Archimedean log size bound. -/
def Width (f : α → 𝓞 K) (h : ℝ) : Prop :=
  ∀ (σ : Arch K) (a), ‖σ (f a)‖ ≤ Real.exp h

structure SensorStep (x : Desk P α) (b : Band) (f : α → 𝓞 K) (y : Desk P α) : Prop where
  dom : y.Dom id x id
  carry : x.Carries id y id
  tag : y.Tag b f
  loss : x.e - y.e ≤ b.ell
  ht (h β : ℝ) (h0 : 0 ≤ h) (hf : Width f h) (hβ : 1 ≤ β)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ) (hr : ∀ v ∈ s, Reward x b f v (r v)) :
    y.ht - x.ht ≤
      (x.e - y.e) * ((h+β)/b.a - wt K * ∑ v ∈ s, r v) + 100 * Real.exp (-β) / b.a

class Sensors (P : Setup K S) : Prop where
  cap {α I : Type} [Fintype I] (x : Desk P α) (v : FinPlace K)
    (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ))
    (hs : Spread v f) (htag : ∀ i, x.Tag (b i) (f i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, (b i).ell
  marker {α I : Type} [Nonempty α] [Finite α] [Fintype I] (v : FinPlace K)
    (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ))
    (hs : Spread v f) : ∃ x : Desk P α, Marker x b f
  sensor {α : Type} (x : Desk P α) (b : Band) (f : α → 𝓞 K) :
    ∃ y, SensorStep x b f y

/-- Pressure package through finite-stage sensing and flows.
Further harvesting consequences are packaged separately. -/
class Laws (P : Setup K S) : Prop extends
    Probing P, Grading P, Angular P, Sensors P

end OAI.NumberTheory.RankCircuits.DeskTheory
