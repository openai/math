module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Channel

/-!
# Orchard roads and prices for estates
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar


namespace Estate

section prices
variable {R : Roster} {S : Shape R} {B : Bunker S}
variable {σ τ : Type} (E : B.Estate σ)
variable (D : B.Ledger) (i : B.I) (pigment : (τ → ℝ) →ₗ[ℝ] (σ → ℝ))

@[instance_reducible]
def counter : Counter S τ where
  O := B.O i
  M := B.M i
  L := (E.L i).comp pigment

def prices : (E.orchard D).Prices (E.counter i pigment) where
  pigment := pigment
  read := B.fee i
  depth := B.depth i

lemma counter_L (x) :
    (E.counter i pigment).L x = E.L i (pigment x) := rfl

lemma counter_H (z) :
    (E.counter i pigment).H z =
      E.H i (pigment ((E.counter i pigment).width z)) ((E.counter i pigment).fee z) := rfl

lemma prices_fee (z) :
    (E.prices D i pigment).fee z = B.fee i ((E.counter i pigment).fee z) := rfl

lemma prices_width (z) :
    (E.prices D i pigment).width z = pigment ((E.counter i pigment).width z) := rfl

lemma prices_read :
    (E.prices D i pigment).read = B.fee i := rfl

variable {E}

lemma Sound.prices_good (s : E.Sound) : (E.prices D i pigment).Good where
  pos := s.positive i
  mem d := B.fee_mem i d
  nonneg := s.fee_nonneg _
  scalar := B.fee_scalar i
  weak hz := E.weak_at hz
  hot hz := E.hot_at hz

end prices

namespace Channel

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {A : Bunker S} {B : Bunker T}
variable {σ τ : Type} {E : A.Estate σ} {F : B.Estate τ}
variable (c : E.Channel F) (D : A.Ledger) (D' : B.Ledger)

def road : (E.orchard D).Road (F.orchard D') where
  w := c.w
  site := c.site

lemma road_w : (c.road D D').w = c.w := rfl
lemma road_site : (c.road D D').site = c.site := rfl
lemma road_pull : (c.road D D').pull = c.pull := rfl

variable {c}

lemma Good.road_good (h : c.Good) (p : A.Filtered) : (c.road D D').Good where
  mem := h.mem p
  valid ha := ⟨h.mem p ha.mem, fun n => by
    change 0 ≤ c.pull _
    rw [← map_zero c.pull]
    exact c.monotone (ha.nonneg (mt h.credit n))⟩
  weak := h.weak
  wide := h.wide

end Channel
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
