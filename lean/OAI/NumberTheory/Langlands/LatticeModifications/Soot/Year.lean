module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram.Trace
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Conveyor

/-!
# Yearly replacement

Use given binary-grain chart (sharp for the rank eye).
Retain any nominated subset of grains (arity 1), and
choose any arity for each other grain. Take literal kernels
for the resulting arrays of grain emissions.
The "rewound" mill comes with its authentication staves
on the ambient wires; so at the actor too, by pushing them.

No cross-year requirements.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Needle Strings

variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}

section

/-- Literal prescription. -/
structure Stave (m : Mill K Badge) (d : Badges → ℕ+) where
  packet (j) : Packet (d j) (m.b.v j)
  proj (j) : Fin (d j) → Mor (m.car {j}) (packet j).core

namespace Stave

variable {d : Badges → ℕ+} (s : Stave m d)

/-- Criterion on the individual grains. -/
structure Sound (ρ : K → ℝ) (F : Badges) (k : Key m) : Prop where
  fresh {j} : j ∈ F.powerset → (s.packet j).Fresh
  small {j} : j ∈ F.powerset → (s.packet j).Small ρ
  channels {j} : j ∈ F.powerset →
    ∃ c, (s.packet j).Shows (m.duo {j} j) c ∧ k.e {j} j = c.e 0 ∧ s.proj j = c.proj

def gram : Gram m d :=
  ⟨fun j => ⟨_, (s.packet j).line, s.proj j⟩⟩

variable {N : Ac.{0}} [Tensor N] {G : TFun K N}

/-- Push to a quotient. -/
def cast (g : Chart m G) : Stave g.mill d where
  packet j := ((s.packet j).map G.toSTFun).post (g.π j)
  proj j t := G.map (s.proj j t) ≫ₐ (G.mul _ _).inv

end Stave
end

section
variable {B : Bench} {H : Heart} (e : B.Eye H) {G : TFun K B.N} {g : Chart m G}
variable (ρ : K → ℝ) (F : Badges) (d : Badges → ℕ+) (old : Finset Badges) (L : ℕ+ → K)
variable (r : Repair g)

structure Heard (s : Stave r.issue d) : Prop where
  sound : s.Sound ρ F r.key
  ribbon {j} : j ∈ F.powerset →
    (s.packet j).ribbon = if j ∈ old then tUnit K else L (d j)
  cast : (s.cast (r.serve g)).Sound B.rank F r.select
  passive : Gram.Traced (w := r.weave) (s.cast (r.serve g)).gram F
  heart : Gram.Observed (w := r.weave) (s.cast (r.serve g)).gram e.eval F

structure Rewound : Prop where
  clean : Clean ρ e.toll F d r
  light : r.mill.Light B.rank F
  flat : r.weave.Flat F
  sep : r.weave.Separates F
  replaced : ∃ send, Replaced e ρ ⟨F, old, send⟩ r
  heard : ∃ s, Heard e ρ F d old L r s

variable {e ρ F d old L r}

private lemma follows {U X Y : K} {f : Mor X (U ⊗ₒ X)} {f' : Mor Y (U ⊗ₒ Y)}
    (h : ArrowEq f f') (eq : X = Y)
    {U' V : B.N} (p : Mor (G U) U') (q : Mor U' V) :
    ArrowEq
      ((G.map f ≫ₐ (G.mul ..).inv ≫ₐ p ▷ₐ _) ≫ₐ q ▷ₐ _)
      ((G.map f' ≫ₐ (G.mul ..).inv ≫ₐ p ▷ₐ _) ≫ₐ q ▷ₐ _) := by
  cases eq
  rw [h.eq]
  exact .rfl

/-- Old grains also retain emissions at the recipient. -/
theorem Rewound.actorKeeps (h : Rewound e ρ F d old L r)
    {J} (hj : J ⊆ old) :
    r.mill.car J = g.mill.car J ∧
      ∀ j ∈ J, ∀ k, ArrowEq (r.mill.turn J j k) (g.mill.turn J j k) := by
  obtain ⟨_, s⟩ := h.replaced
  refine ⟨congrArg G (s.keeps.carrier.obj hj), fun j i k => ?_⟩
  exact follows (s.keeps.turn hj j i) (s.keeps.carrier.obj hj)
    (g.db j) (g.mill.proj j k)

end

class YearLaw : Prop where
  rewind {K : Ac.{0}} [Tensor K] {ρ : K → ℝ} {m : Mill K Badge}
    {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {g : Chart m G}
    {F : Badges} {d : Badges → ℕ+} {old : Finset Badges} {L : ℕ+ → K}
    (shop : Shop e G ρ)
    (b : Spigot.IsRank ρ) (w : Spigot.Supply ρ)
    (ribbon : ∀ n : ℕ+, (n : ℕ) * ρ (L n) = 1)
    (mv : m.Valid F) (ml : m.Light ρ F) (mh : m.Heated F)
    (gv : g.Valid F) (gs : g.weave.Sharp e.toll F) (gf : g.weave.Flat F)
    (sub : old ⊆ F.powerset) (one : ∀ j ∈ old, d j = 1) :
    ∃ r : Repair g, Rewound e ρ F d old L r

end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
