module

public import OAI.NumberTheory.Langlands.ULPlan.Total

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step

/-!
# Bank geometry for positive lifting

Think of a map q : X → T and the desired relation row at one
corner. X at the corner is a positive marked value (possibly a
subvalue, for paid applications). Its width x is strictly positive.
For somewhat smaller width x−c we ask for kernel estimates on
fresh slow markers. The role of this file is to specify the raw
requirements.

* The total word (width x) at the corner is a composite of a
  seed at an exact width, and a frozen word (including a final
  marker). We ask for cuts K at this total and on fresh words
  of width x−c with slower markers.
* K must be respected under all bare integral matrices (between
  totals at x, only endomorphisms will be used).
* At x−c, rank of K is at least a prescribed k, times the
  normalization for that auxiliary.
* Conclusion of the raw part: a row of bare seed arrows into
  one such seed meeting K and securing rank ≳ k.

We allow extra token reservations on top of the frozen word.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type}

/-- Strict width on a face. -/
def Sunny (F : Face) (x : Qty) : Prop :=
  F.supports x ∧ ∀ a ∈ F, 0 < x a

structure Farm (M : Machine I) where
  st : Station I
  p : Lamps M
  x : Qty
  c : Qty
  frozen : Grain M.N
  mark : I → Marker
  reserve : I → Tokens := fun _ => ∅
  roles : Roles I
  region : Region M
  P : Battery M
  h : ℝ

variable {M : Machine I}

namespace Farm

variable (b : Farm M)

abbrev U := b.st.U
abbrev F := b.st.F
abbrev hedge : Hedge M := { st := b.st, roles := b.roles, region := b.region }

def Normalized (w : Grain M.N) (m : I → Marker) (a : ℝ) : Prop :=
  Tendsto (fun i => (b.st.s i).unit (m i) * (M.bench i).rank (w.aux i)) b.U.f (𝓝 a)

structure Stable : Prop where
  aboard : Aboard b.st b.p
  clear i : (b.p i).τ = 0
  scale : ∃ σ, 0 < σ ∧ Tendsto (fun i => (b.p i).eye.scale) b.U.f (𝓝 σ)
  active : b.F.Nonempty
  weather : Sunny b.F b.c
  delta : Sunny b.F (b.x - b.c)
  finalMark : FinalMarker b.U b.st.K b.F b.mark
  frozenNorm : b.Normalized b.frozen b.mark 1
  frozenWidth : HasWidth b.U b.F b.frozen.w b.frozen.width
  frozenAllowed : Allowed b.U b.st.K b.F b.frozen.w
  frozenMark : ∀ᶠ i in b.U.f, (b.mark i).word ⊆ b.frozen.w i
  frozenSpare : Spare b.U (fun i => b.frozen.w i \ (b.mark i).word)
  reserve_spare : Spare b.U b.reserve
  reserve_valid : ∀ᶠ i in b.U.f, b.reserve i ⊆ (b.st.K i).tokens
  has_role : HasRole b.U b.roles
  bank : BankZone b.U b.region
  tends : Tendsto (fun i => (M.bench i).rank (b.P i)) b.U.f (𝓝 b.h)

/-- A fresh exact-width seed word. -/
structure FreshWord (w : Grain M.N) (y : Qty) : Prop where
  usage : Usage b.U b.st.K b.F b.roles w.w
  width : w.width = y
  year : ∀ᶠ i in b.U.f, w.year i = y
  fresh : ∀ᶠ i in b.U.f, Disjoint (w.w i) (b.frozen.w i ∪ b.reserve i)

structure Seed (w : Grain M.N) (y : Qty) : Prop
    extends b.FreshWord w (y - b.frozen.width) where
  aux : w.aux = b.P

structure Slow (w : Grain M.N) (r : ℝ) : Prop
    extends b.FreshWord w (b.x - b.c) where
  stamped : ∃ m, b.Normalized w m r ∧
    ∀ᶠ i in b.U.f, (m i).For b.F ∧ b.st.Gate (m i) ∧ (b.st.K i).Marked (w.w i) (m i)

abbrev whole (g : Grain M.N) := g.box.mul b.frozen.box

def solo {s g} (f : Shoot M s g) : Tape M s.box g.box :=
  fun i _ _ => f.val i

abbrev carry {s g : Grain M.N} (f : Shoot M s g) :
    Tape M (b.whole s) (b.whole g) :=
  (solo f).wr b.frozen.box

variable [Serre.Available.{0}]

abbrev G := (Heart.step b.U (fun i => (b.p i).H)).C
abbrev plan := Heart.plan b.U (fun i => (b.p i).H)
abbrev val (a : Batch M.N) : b.G := b.plan.totalObj (glow b.p a)
abbrev map {a d} (f : Tape M a d) : Mor (b.val a) (b.val d) :=
  b.plan.totalMap _ _ (f.map b.p)


/-- A cut at a target, stable and with access to cuts sufficiently
large on lower words preserved into it. -/
structure Fund (k : ℝ) (g : Grain M.N) where
  cut : Sb (b.val (b.whole g))
  endos (f : Tape M (b.whole g) (b.whole g)) :
    (b.map f).push cut ≤ cut
  lower w r : b.Slow w r →
    ∃ V : Sb (b.val w.box), k * r ≤ (len b.G).sb V ∧
      ∀ f : Tape M w.box (b.whole g), (b.map f).push V ≤ cut

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Flight
