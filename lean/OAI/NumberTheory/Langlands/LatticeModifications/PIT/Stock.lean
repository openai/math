module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Hiring

/-!
# Fielding annual capsules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter

local instance {N : Ac.{0}} [Tensor N] (Y : N) : Nonempty (Spigot Y) :=
  ⟨⟨tUnit N,0⟩⟩

variable {I D ι : Type} {M : Machine I}

/-- Drawer pattern: one lane and a supply of disjoint roles for
multiple axes. Includes a start offset for freshening if required. -/
structure LoomPlan where
  l : Lane
  j : ℕ → ℕ

namespace LoomPlan

def hireFrom (l : Lane) (r : Set ℕ) (b : ℕ := 0) : LoomPlan :=
  ⟨l, hire r b⟩

structure Sound (P : I → LoomPlan) (s : Station I) (r : Roles I) : Prop where
  grows : Supply.Growing s.U (fun i => (P i).l)
  inj : ∀ᶠ i in s.U.f, Function.Injective (P i).j
  reaches (t : ℕ) :
    Blueprint.Reaches s.U s.K s.F (fun i => (P i).l) r (fun i => (P i).j t)

theorem hireFrom_sound {s : Station I} {l : I → Lane} {r : Roles I} {b}
    (g : Supply.Growing s.U l) (h : ∀ᶠ i in s.U.f, (s.K i).Has s.F (l i))
    (m : ManyRoles s.U r) (p : Pocket s.U l b) :
    Sound (fun i => hireFrom (l i) (r i) (b i)) s r :=
  ⟨g,m.hiring.mono fun _ u => (u _).1,fun t =>
    ⟨g,h,m.hire_pocket g p t,m.hiring.mono fun _ u => ((u _).2 t).1⟩⟩

def foot (P : LoomPlan) (t : ℕ) (F : Face) (p : Blueprint) : Tokens :=
  p.reserve F P.l (P.j t)

theorem disjoint_foot (P : LoomPlan) (h : Function.Injective P.j)
    {t t' : ℕ} (ne : t ≠ t') (F G : Face) (p q : Blueprint) :
    Disjoint (P.foot t F p) (P.foot t' G q) :=
  Blueprint.disjoint_reserve (h.ne ne)

variable (P : LoomPlan) (t : ℕ) (F : Face) (p : Blueprint) (k : ℕ)

/-- Deterministic annual ingredients; rewards and sparks chosen
based solely on rank and spark criterion for the year. -/
def make {N : Ac.{0}} [Tensor N] {r : Graded N Grade} {mode : Type}
    (rank : N → ℝ) (accept : mode → ButtonPass r) : Capsule r p.n mode where
  k := k
  foot := P.foot t F p
  word := p.chip F P.l (P.j t) k
  anchor := p.anchor F P.l (P.j t) k
  spark _ d := Classical.epsilon (accept d _)
  aux := Classical.epsilon fun X => rank X = ((side p.n k : ℝ)^p.n)⁻¹

end LoomPlan

namespace Forge

variable (p : Forge M)

/-- Footprint independently of refinement. -/
abbrev footprint (P : I → LoomPlan) (t : ℕ) (F : Face) (i : I) :=
  (P i).foot t F p.blueprint

def maxRef (P : I → LoomPlan) (i : I) := p.blueprint.cap (P i).l.n

def pack (P : I → LoomPlan) (t : ℕ) (F : Face) (g : Guard M) (k : I → ℕ) :
    p.Box := fun i =>
  (P i).make t F p.blueprint (k i) (M.bench i).rank
    (fun d _ => p.Valid g i (k i) d)


variable {p} {P : I → LoomPlan} {t : ℕ} {s : Station I}
  {r : Roles I} (h : LoomPlan.Sound P s r) {g : Guard M}

include h

theorem grows_max (p : Forge M) : Tendsto (p.maxRef P) s.U.f atTop :=
  p.blueprint.tendsto_cap.comp h.grows

theorem usage_footprint (p : Forge M) (t) :
    Usage s.U s.K s.F r (p.footprint P t s.F) :=
  (h.reaches t).reserve_usage _

theorem footprint_reserve (p : Forge M) (t) :
    Reserve s (p.footprint P t s.F) :=
  let v := usage_footprint h p t
  { v with roles := .of_forall fun _ _ _ => trivial }

theorem ready_pack (xs : s.F.supports p.x) (xp : 0 ≤ p.x)
    {k} (tend : Tendsto k s.U.f atTop) (lim : k ≤ᶠ[s.U.f] p.maxRef P)
    (stock : p.Stock s g (p.footprint P t s.F) k) :
    p.Ready s g r (p.pack P t s.F g k) := by
  refine ⟨usage_footprint h p t,tend,?_⟩
  filter_upwards [stock,(h.reaches t).supplies (p:=p.blueprint) xs xp,lim] with i st z lim
  have b := z _ lim
  exact ⟨b.chip_ok,b.disj,
    fun j d => Classical.epsilon_spec (st d _ (b.chip_ok j)),
    b.anchor_inside,b.anchor_disjoint,b.anchor_width,
    Classical.epsilon_spec ((M.bench i).has_rank _ (by positivity))⟩

end Forge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
