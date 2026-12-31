module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Reckon

/-!
# A frozen-tray trace with one pitch tuning
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} {T : Tray} {F : Face}

/-- Road-test assumptions and data. -/
structure Road (U : UFrame I) (N : I → Ac.{0}) [∀ i, Tensor (N i)]
    (P : Settings) (T : Tray) (F : Face) where
  σ : ℕ → (Col → ℝ) → ℝ
  tuned : P.Tuned T F σ
  c : ∀ i, Cost (N i)
  r : I → RateCard
  w : ∀ i, Weave (N i) Badge
  stock : ∀ᶠ i in U.f, Stock T.badges (c i) (w i)
  oracle : Oracle U (T.shelf F) P.t r c w σ

namespace Road
variable (d : Road U N P T F) {s : ℕ} {x : Badge} {Y : Badges} {A : Tokens}

abbrev b (i) := T.weaveBook (d.w i)

def rank (Y : Badges) (i) := (d.c i).rank ((d.w i).b.v Y)

def weight (A : Tokens) (i) := (d.c i).rank ((d.b i).v A)

def wage (x : Badge) : Wage I := ⟨fun i => (d.r i).rate x,fun _ => RateCard.pos ..⟩

include d in lemma cal : Calendar T F := d.tuned.toCalendar

include d in lemma names : T.Names := d.cal.names

lemma prices : T.Prices U d.r := fun _ a _ b => d.oracle.core.speed a b

lemma sorted : ∀ᶠ i in U.f, (d.r i).Sorted T := d.prices.sorted

lemma wage_eq (h : Hit T F s x Y) : ∀ᶠ i in U.f, (d.r i).unit Y = (d.wage x).num i :=
  d.sorted.mono fun _ => h.unit

lemma unary (h : Hit T F s x Y) :
    Tendsto (fun i => d.rank Y i / (d.wage x).num i) U.f (𝓝 (d.σ s (width Y))) := by
  apply (d.oracle.core.rank h.toUnary).congr'
  filter_upwards [d.wage_eq h] with i h
  rw [h]; rfl

open scoped Ac in
def wheel (a : Cell Badge) (i) : Spigot ((d.w i).v a) :=
  letI : Nonempty (Spigot ((d.w i).v a)) := ⟨tUnit _,0⟩
  Classical.epsilon fun v => v.Rotor (d.c i).rank

lemma wheel_rotor (a) : ∀ᶠ i in U.f, (d.wheel a i).Rotor (d.c i).rank :=
  d.stock.mono fun _ h => Classical.epsilon_spec (h.workshop.supply _)

variable {v : Vessel T F P.R}

lemma precise (v : Vessel T F P.R) :
    P.Precise v.pad d.σ v.s (bonus v.p v.s) v.h :=
  d.tuned.price v.ticket v.active

def toll (v : Vessel T F P.R) (Y : Badges) (i) :=
  (d.c i).loss ((d.w i).gate Y v.d (d.wheel v.d i))

lemma toll_low (h : v.Panel Y) :
    ∀ᶠ i in U.f, d.toll v Y i ≤ P.ε v.pad * (d.wage v.x).num i := by
  have g := d.oracle.gate _ _ _ v.wall_pos (P.εpos v.pad) (bonus_pos v.p v.s)
    _ _ _ _ _ _ v.fee h.hit.toUnary h.appends v.bound h.width v.lower (d.precise v).grain

  filter_upwards [d.wage_eq h.hit,d.wheel_rotor v.d,g] with i e r g
  rw [← e]
  exact g _ r

lemma tab_toll (h : v.Panel Y) :
    Tab U (d.wage v.x) (d.toll v Y) (P.ε v.pad) := Tab.make (d.toll_low h)

end Road

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
