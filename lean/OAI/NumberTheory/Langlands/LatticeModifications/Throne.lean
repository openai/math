module

public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet

/-!
Chart books and unary tables for arbitrary crowns.

* `k.chart paint`: chart book for arbitrary painting into palette space.
* `k.table z`: province, calls and chart books for every painting
  in a unary quake fitted by the diadem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open AG Supply

section

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Diadem

variable (D)

def call (z) (x : g.Sites z) : D.A.Call where
  F := l.field
  t := D.stamp.t
  p := (g.costume z x).pilot
  d := g.stone z x

theorem available (z x) : (D.call z x).Available :=
  ⟨D.stamp.nonzero, D.stamp.small⟩

end Diadem

namespace Crown

theorem run (z) (x : g.Sites z) (X h v) :
    (D.call z x).run X v = k.fee X h v (k.loc z x) := rfl

open Classical in
def rate (X : D.Rig) : g.Palette →ₗ[ℝ] EPicR X.farm.special.gd :=
  if h : k.on X then k.price X h else 0

open Classical in
def bill (X : D.Rig) : VDivR X.farm.param →ₗ[ℝ] k.B.Site → ℝ :=
  if h : k.on X then k.fee X h else 0

theorem rate_on (X h) : k.rate X = k.price X h := dite_eq_left h

theorem bill_on (X h) : k.bill X = k.fee X h := dite_eq_left h

def chart {σ : Type} (paint : (σ → ℝ) →ₗ[ℝ] g.Palette) : D.A.ChartBook σ where
  ok := k.on
  price X := (k.rate X).comp paint

theorem chart_price {σ : Type} (paint : (σ → ℝ) →ₗ[ℝ] g.Palette) (X h x) :
    (k.chart paint).price X x = k.price X h (paint x) := by
  change k.rate X _ = _
  rw [k.rate_on X h]

end Crown

end

variable {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} (k : Crown D)

theorem Rise.solo_sound (g : Rise l Unit) (z) : (g.solo z).SoundWave :=
  g.neutral ()

namespace Crown

abbrev book (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) :=
  k.chart (g.split.comp (g.one.toLinearMap.comp paint))

abbrev table (z) : (g.solo z).Table (g.solo_sound z) D.A where
  P := k.province
  fee := k.bill
  call x := D.call z (fun _ => x)
  book := k.book

theorem table_price (z f paint X h x) :
    ((k.table z).book f paint).price X x = k.price X h ((g.solo z).dyer (g.solo_sound z) f paint x) :=
  k.chart_price _ X h x

theorem chamber (ho : g.Ordinary) (z f paint) :
    (k.table z).book f paint = D.A.alcove ((g.solo z).dial (g.solo_sound z) f paint) := by
  apply (show ∀ x y : D.A.ChartBook f,
    x.ok = y.ok → x.price = y.price → x = y from by
      rintro ⟨_,_⟩ ⟨_,_⟩
      simp +contextual)
  · exact funext fun X => eq_true (k.ordinary ho X)
  funext X
  apply LinearMap.ext
  intro x
  rw [k.table_price z _ _ X (k.ordinary ho X), Rise.Dye.price_def,
    (k.valid X _).zero ho, LinearMap.zero_apply, map_zero, add_zero]
  rfl

variable {k}

theorem sound {c : Census} (a : c.accept k) (b : k.province.Honest)
    {z} (hz : D.Fits z) : (k.table z).forecourt.Sound (c.emblem l) where
  honest := b
  inside := k.inside hz
  magic j v e := province_open a b j v (e.symm ▸ k.inside hz)
  available _ := D.available ..

theorem worthy_of_casts {c : Census} (a : c.accept k) (b : k.province.Honest)
    {z} (hz : D.Fits z) (hc : ∀ {f : Face} {paint}, f.Nonempty →
      (g.solo z).Brackets f paint → ((k.table z).joint f paint).Casts) :
    (k.table z).Worthy (c.emblem l) where
  sound := sound a b hz
  casts := hc
  chamber ho := chamber k (fun _ => ho) z
  ok _ _ _ _ := rfl
  price _ _ _ _ X _ _ h :=
    congrArg (fun u => k.rate X (g.split (g.one u))) h

end Crown

namespace Sunset.Tables

/-- Enamel: these tables are realized by approved crowns. -/
structure Enamel {s : Sunset l} (b : s.Tables) (c : Census) : Prop where
  ready : b.Ready (c.emblem l)
  from_crown (q : l.Quake) (h) : s.Fits q → q.Divided →
    ∃ k : Crown (s.diadem q h), c.accept k ∧ b.table q h = k.table (fun _ => q.tag)
  call (q : l.Quake) (h x) :
    (b.table q h).call x = (s.diadem q h).call (fun _ => q.tag) (fun _ => x)

end Sunset.Tables

end OAI.NumberTheory.Langlands.LatticeModifications
