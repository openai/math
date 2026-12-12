module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UnramDescend

/-!
# From a period in the group to all algebraic representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

open Deep Arith.Local

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ}

local notation "incQ" => (algebraMap ℚ_[p] (Qpbar p))
local notation "incD" => (algebraMap ℚ_[p] (BD p))
local notation "incB" => (algebraMap (Qpbar p) (BD p))

variable {B : Subalgebra ℚ_[p] (BD p)} {H : Subgroup (GQp p)}

namespace AlgRep
variable {m : Type} [DecidableEq m] [Fintype m] (f : AlgRep G p m)

/-- Postcompose a representation valued in `G`. -/
def onRep {Γ : Type} [Group Γ] {r : Γ →* GL n ℚ_[p]} (mem : ∀ g, r g ∈ G.pts ℚ_[p]) :
    Γ →* GL m ℚ_[p] :=
  MonoidHom.mk' (f.funAt ℚ_[p] ∘ r)
    (fun g h => (congrArg (f.funAt _) (map_mul r g h)).trans (f.mul (mem _) (mem _)))

lemma period {r : H → GL n ℚ_[p]} (mem : ∀ g, r g ∈ G.pts ℚ_[p])
    {x} (hx : x ∈ G.pts (BD p)) (hp : IsPeriod r x) :
    IsPeriod (f.funAt ℚ_[p] ∘ r) (f.funAt (BD p) x) := by
  intro g
  have nm := f.natural (Algebra.ofId ℚ_[p] (BD p)) (mem g)
  have nx := f.natural (BD.act g.val).toAlgHom hx
  exact (congrArg₂ (· * ·) nm nx).trans
    ((f.mul (G.map_mem _ (mem g)) (G.map_mem _ hx)).symm.trans
      (congrArg _ (hp g)))

lemma mem {x} (hx : x ∈ G.pts (BD p)) (hxB : GLIn B x) :
    GLIn B (f.funAt (BD p) x) := by
  obtain ⟨y,rfl⟩ := hxB.range
  rw [← f.natural B.val ((G.map_mem_iff _ Subtype.val_injective).mp hx)]
  exact GLIn.val ..

end AlgRep

theorem of_group_period {r : H → GL n ℚ_[p]} (mem : ∀ g, r g ∈ G.pts ℚ_[p])
    {x} (hx : x ∈ G.pts (BD p)) (hxB : GLIn B x) (hp : IsPeriod r x) :
    PeriodProperty G B r :=
  fun _ _ _ f => ⟨_,f.mem hx hxB, f.period mem hx hp⟩

/-- We can take the group-valued period in BdR, as long as we have
`B`-periods in the standard representation and good descent. -/
theorem of_standard_period (reg : ConstRegular B) (act : ActStable B)
    (ho : IsOpen (H : Set (GQp p)))
    {r : H → GL n ℚ_[p]} (mem : ∀ g, r g ∈ G.pts ℚ_[p])
    {x} (hx : x ∈ G.pts (BD p)) (hp : IsPeriod r x) (ht : BTrivial B r) :
    PeriodProperty G B r :=
  fun _ _ _ f => BTrivial.of_hull reg act ho
    (of_group_period mem hx (hp.hull_of_trivial ho ht) hp _ f)

theorem of_unram_period (reg : ConstRegular B) (act : ActStable B)
    {r : H →* GL n ℚ_[p]} (mem : ∀ g, r g ∈ G.pts ℚ_[p])
    {U : Subgroup (GQp p)} (o : IsOpen (U : Set (GQp p))) (le : U ≤ H)
    (h : H ⊓ inertia p ≤ U)
    (ht : PeriodProperty G B (r ∘ Subgroup.inclusion le)) :
    PeriodProperty G B r :=
  fun _ _ _ f => BTrivial.of_unram (ρ := f.onRep mem) reg act o le h (ht _ f)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
