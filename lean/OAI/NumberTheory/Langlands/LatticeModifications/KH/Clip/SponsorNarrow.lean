module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipSplit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench

/-!
# Narrow readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

open Supply PIT

private theorem quote {B : Bench} {p : Lamp B} (n : Paycheck.Narrow p)
    {X} (S T : p.Cut X) :
    p.ν (S.defect T) = gap S T := by
  have d (x) : p.τ.app x = 0 := by rw [n.zero]; rfl
  rw [Lamp.Shade.cost_of_zero _ (d _), n.factor, one_mul, Lamp.Shade.loss_inf]; rfl

section

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M} {b : ℕ}
  {punch : XP.Brand M} {a : ℚ} {g : Paycheck.Award M} {r : Qty → ℚ → ℝ}
  {D : Duplex p ℚ} {A : I → Tokens} {m : I → Marker} {x : Qty} {y w : ℚ}

theorem quote_tendsto
    (n : ∀ᶠ i in s.U.f, Paycheck.Narrow (p i))
    (P Q : Plate p) {k : ℝ} :
    Tendsto (plateQuote s P Q A m) s.U.f (𝓝 k) ↔
      Tendsto (fun i => gap (P i (A i)) (Q i (A i)) / s.unit m i) s.U.f (𝓝 k) := by
  apply tendsto_congr'
  filter_upwards [n] with i ni
  exact congrArg (· / _) (quote ni _ _)

variable (t : Paycheck.Target s b punch a g r D)
include t

theorem fee_gap_iff (hy : XP.Live s.F a x y) (hm : OrdMark s x A m) {k : ℝ} :
    Tendsto (plateQuote s ⊤ (D.hi y) A m) s.U.f (𝓝 k) ↔
      Tendsto (fun i => gap ⊤ ((g.plate p y).cut i (A i)) / s.unit m i) s.U.f (𝓝 k) := by
  rw [quote_tendsto t.narrow]
  apply tendsto_congr'
  filter_upwards [t.alike hy hm] with i e
  rw [← e]; rfl

theorem cost_gap (hy : XP.Live s.F a x y) (hm : OrdMark s x A m) :
    Tendsto (fun i => gap ((g.plate p y).cut i (A i)) ⊥ / s.unit m i) s.U.f (𝓝 (r x y)) := by
  simp only [gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  exact t.price hy hm

theorem anti_gap (hy : XP.Live s.F a x y) (hw : XP.Live s.F a x w) (le : y ≤ w)
    (hm : OrdMark s x A m) :
    Tendsto (fun i => gap ((g.plate p w).cut i (A i)) ((g.plate p y).cut i (A i)) / s.unit m i)
      s.U.f (𝓝 0) :=
  (quote_tendsto t.narrow _ _).mp (t.anti hy hw le A m hm)

end

open Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {Y : Years K S}
  {U : UFrame I} {F : Face} {r : S.Records}
  {a : ℚ} {d : ℕ} {x : Qty} {y : ℚ}
  {t u v : XP.Narrow Y} {f g h : Qty → ℚ → ℝ}

local notation "pa" => XP.brow t r y
local notation "pb" => XP.brow u r y
local notation "pc" => XP.brow v r y
local notation "s" => r.station U F

theorem cloven
    (n : ∀ᶠ i in U.f, Paycheck.Narrow ((Y i).lamp))
    (A : XP.Brilliance t U F a r d f)
    (B : XP.Brilliance u U F a r d g)
    (C : XP.Brilliance v U F a r d h)
    (live : XP.Live F a x y)
    (add : h x y = f x y + g x y)
    (ca : XP.Quoin v t U F r x y y)
    (cb : XP.Quoin v u U F r x y y)
    (cover : ∀ L m, OrdMark s x L m →
      Tendsto (fun i => gap ⊤ (pa i (L i) ⊔ pb i (L i)) / (s).unit m i) U.f (𝓝 0)) :
    XP.Cloven t u v U F r x y := by
  have n' : ∀ᶠ i in (s).U.f, Paycheck.Narrow ((Y.lamp r) i) := n
  have cuts L m (e : OrdMark s x L m) :
      Tendsto (plateQuote s (pa ⊓ pb) pc L m) U.f (𝓝 0) ∧
      Tendsto (plateQuote s pc (pa ⊓ pb) L m) U.f (𝓝 0) := by
    have fc := C.fee live e
    rw [add] at fc
    let q := fun P Q {k} =>
      quote_tendsto (A := L) (m := m) (k := k) n' P Q
    have ia := (q pc pa).mp (ca L m e)
    have ib := (q pc pb).mp (cb L m e)
    have ja := (q ⊤ pa).mp (A.fee live e)
    have jb := (q ⊤ pb).mp (B.fee live e)
    have jc := (q ⊤ pc).mp fc
    obtain ⟨j,k⟩ := split_inf (w := (s).unit m) (fun i => pa i (L i)) (fun i => pb i (L i))
      (fun i => pc i (L i)) (.of_forall fun _ => (Scale.unit_pos ..).le)
      ja jb jc (cover L m e) ia ib
    exact ⟨(q (pa ⊓ pb) pc).mpr j, (q pc (pa ⊓ pb)).mpr k⟩
  exact ⟨fun L m e => (quote_tendsto (A := L) (m := m) n' ⊤ (pa ⊔ pb)).mpr (cover L m e),
    fun L m e => (cuts L m e).1, fun L m e => (cuts L m e).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
