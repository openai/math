module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Heating one horizontal station

Office: basis plus all issuable orders. Requires bare frame, unary.
Keystone criterion from approval of basis and rise criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open Supply PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {p : ∀ i, Lamp (x i).bench}

variable (t : Torches x p) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

@[instance_reducible]
def office : Office (x.machine m) ℚ where
  lamp := p
  mask _ := ()
  duo := t.duo F a m

@[instance_reducible]
def decree : Edict (x.machine m) ℚ (Option F) where
  toWharf := x.wharf m U F
  head := head F a
  toOrders :=
    basis (m.station U F) (head F a) (t.office F a m) ⊔
    (t.office F a m).orders (m.station U F) (m.station U F).Open (head F a)

@[instance_reducible]
def axis (s : ℕ → ℕ) (w : Qty) (c : ℚ) : Forge (x.machine m) :=
  chandler (t.punch m) (F.light s) 3 w c

def Joined (b : x.Buttons) := ∀ᶠ i in U.f, (t i).Joins F (m i) (b i)

/-- Station commitments atop a bare age. -/
structure Funds (b : x.Buttons) (s : ℕ → ℕ) (d : Deck U) : Prop where
  age : x.Age U b s d F m
  lit : t.LitUp U F a m (F.light s)
  aboard : Aboard (M := x.machine m) (m.station U F) p
  floor : unitFloor (M := x.machine m) (m.station U F) p
  joined : t.Joined U F m b

variable {t U F a m} {b : x.Buttons} {s : ℕ → ℕ} {d : Deck U}

lemma funds_narrow (t : Narrow x)
    (age : x.Age U b s d F m) (g : t.LitUp U F a m (F.light s))
    (j : t.Joined U F m b) :
    t.Funds U F a m b s d :=
  ⟨age,g,age.aboard,age.floor,j⟩

lemma injective : (head F a).Injective F := by
  intro w w' c c' h h' e
  refine ⟨funext fun i => ?_,congrFun e none⟩
  by_cases hi : i ∈ F
  · exact congrFun e (some ⟨i,hi⟩)
  · exact (h _ hi).trans (h' _ hi).symm

namespace Funds

variable (g : t.Funds U F a m b s d)
include g

lemma ci : U.CI := by
  obtain ⟨_,h⟩ := g.age.decks.nonempty
  exact (g.age.decks.valid.tempo _ h).ci

lemma basic : (t.decree U F a m).Basic where
  stock := g.age.basic.stock
  guard := g.age.basic.guard
  bank := g.age.basic.bank
  roles := g.age.basic.roles
  exterior_bank := g.age.basic.exterior_bank
  exterior_roles := g.age.basic.exterior_roles
  heading := head_valid g.age.nonempty g.lit.pos

lemma fluent : (t.office F a m).Fluent (m.station U F) (head F a) where
  aboard := g.aboard
  heading := g.basic.heading
  regular := ⟨g.lit.pledge.rates,g.lit.stretch,g.lit.pledge.sales⟩

lemma ray : (t.office F a m).Ray (m.station U F) (head F a) := by
  obtain ⟨i,hi⟩ := g.age.nonempty
  obtain ⟨r,e⟩ := g.lit.unary
  have ax : Live F a (Euler.axis i) 0 := live_axis le_rfl g.lit.pos.le e.subset ⟨i,hi⟩
  refine ⟨Euler.axis i,fun k hk => ?_⟩
  have z : (t.duo F a m).zone (k • Euler.axis i) 0 := by
    have h := ax.scale hk; rw [mul_zero] at h; exact h
  refine ⟨z,?_⟩
  change OrdLE _ _ _ (t.duo F a m |>.hi 0)
  conv => lhs; rw [← g.lit.pledge.flat.zero]
  exact g.lit.pledge.rates.anti z z (by change 0 ≤ (0:ℚ) - 0; simp) false

lemma keystone
    (approval : (t.office F a m).Approves (m.station U F) (m.station U F).Open
      (head F a) (basis (m.station U F) (head F a) (t.office F a m)))
    (rise : (t.decree U F a m).Rise) :
    Keystone (t.decree U F a m) (t.office F a m) where
  basic := g.basic
  guard := rfl
  inj := injective
  rise := rise
  aboard := g.aboard
  floor := g.floor
  regular := g.fluent.regular
  ray := g.ray
  basis := ⟨fun _ _ => Or.inl, fun _ _ _ => Or.inl, fun _ => Or.inl⟩
  appro := {
    motion := fun fee q => Or.rec (approval.motion fee q) id
    fired := fun k p f hp => Or.rec (approval.fired k p f hp) id
    apart := fun d => Or.rec (approval.apart d) id
  }

lemma candles (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    {w c} (live : Live F a w c) :
    (t.axis F m s w c).Candles (m.station U F) (t.office F a m).duo (head F a)
      (pace w c) := by
  let : (m.station U F).U.CI := g.ci
  exact g.lit.pledge.candles g.aboard.toAdjusted peer live

lemma stocks (w c) :
    (t.axis F m s w c).Stocks (m.station U F) (.any _) := by
  let : (m.station U F).U.CI := g.ci
  exact g.lit.pledge.mints.chandler_stocks

end Funds

/-- Candle criterion for backing, even when using a different forge. -/
lemma backs {z : Forge (x.machine m)} {θ}
    (ax : z.Axis (m.station U F) θ)
    (candles : z.Candles (m.station U F) (t.office F a m).duo (head F a) θ) :
    z.Backs θ (t.decree U F a m) := by
  refine ⟨ax, fun E hE => ?_⟩
  obtain ⟨k,hk,h⟩ := candles.endorsed E hE
  exact ⟨k,hk,fun _ l e _ y _ s => Or.inr (h _ l e _ y _ s)⟩

lemma Funds.backs (g : t.Funds U F a m b s d)
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    {w c} (live : Live F a w c) :
    (t.axis F m s w c).Backs (pace w c) (t.decree U F a m) :=
  Torches.backs (chandler_axis live) (g.candles peer live)

variable {a' : ℚ}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.XP.Live.larger {w c} (l : Live F a w c) (e : a ≤ a') : Live F a' w c :=
  ⟨l.white,l.nonneg,l.le.trans (mul_le_mul_of_nonneg_right e
    (Finset.sum_nonneg fun _ _ => l.white.nonneg _))⟩

lemma LitUp.sub {k} (g : t.LitUp U F a' m k) (pos : 0 < a) (e : a ≤ a') :
    t.LitUp U F a m k where
  pos := pos
  unary := g.unary
  stretch := by
    intro w c l y hy le
    change Live F a _ _ at l
    refine ⟨⟨hy,l.nonneg,l.le.trans ?_⟩,(g.stretch _ _ (l.larger e) _ hy le).2⟩
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le i) pos.le
  pledge := {
    flat := ⟨rfl,g.pledge.flat.low,g.pledge.flat.zero⟩
    rates := {
      white := Live.white
      zone := id
      low := fun l => g.pledge.rates.low (Live.larger l e)
      anti := fun l l' => g.pledge.rates.anti (Live.larger l e) (Live.larger l' e)
      kill := fun l => g.pledge.rates.kill (Live.larger l e)
      bounded := fun l => g.pledge.rates.bounded (Live.larger l e)
    }
    sales := by
      intro w c l i
      have h := g.pledge.sales w c (Live.larger l e) i
      exact ⟨fun _ _ w => Live.add w l,fun z => h.free (Live.larger z e),
        fun z => h.blend (Live.larger z e)⟩
    quotes := fun w =>
      let ⟨r,hr,h⟩ := g.pledge.quotes w
      ⟨r,hr,fun c l => h c (l.larger e)⟩
    mints := g.pledge.mints
    pitch := by
      intro k w c hk l Y E f hf
      have l' : Live F a (k • w) (k • c) := by
        simpa only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using!
          l.scale (t := k) (by positivity)
      have h := g.pledge.pitch k _ _ hk (l.larger e) f hf
      exact ⟨h.plain,fun _ _ z => Live.add z l',fun z => h.pay (Live.larger z e),
        fun _ _ z => h.cube _ _ (fun v => Live.larger (z v) e)⟩
  }

lemma Funds.sub (g : t.Funds U F a' m b s d) (pos : 0 < a) (e : a ≤ a') :
    t.Funds U F a m b s d :=
  ⟨g.age,g.lit.sub pos e,g.aboard,g.floor,g.joined⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
