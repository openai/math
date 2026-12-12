module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LimitDiagrams
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CappedStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DistanceUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PageGate

/-!
# A season: realization at finite level

Interface *Arithmetic estimates* H4c, K3.4.
At fixed k, `G` models young (bottom zero) systems after
replica completion, including recentered states.
Casts give the rehearsal:
dyadic replica number (exponent n) together with representatives,
chosen continuously on each state space,
and metadata (cueN, cueJ: “starting level” and “bottom index” in realization).
Season packages a filter of casts allowing arbitrary extra accuracy
requests while covering **every** sufficiently large replica number.
`FiniteCompatibility` says which tests are honored in the limit. The realized
states for these tests (`Plays`) include expressions built with
actual tensor, gate and chord operations on templates and cast states.
Thus shared factors may use shared representatives. A value defined
by an operation need not be *identical* to another representative
of the same limit point; rather normalized distance goes to zero.

Here we give an interface parametrized over target systems V;
in the model we specialize V to the centered system Dome with
the chosen auxiliary supply and `sheet` to actual heat templates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Glow

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped Topology unitInterval Alphabet

variable [Digit] {A : Arena} (G : Glow A) (F : ThermalInput)
  (V : Safe F.C.mood → Type 1) [∀ R, MetricSpace (V R)]

structure Cast where
  n : ℕ
  act {X : Type} [Alphabet X] : C(G X, V (F.page n X))
  cueN : ℕ
  cueJ : F.J

structure Season where
  L : Filter (G.Cast F V)
  large : L.map Cast.n = atTop

variable {G F V} (s : G.Season F V)

namespace Season

instance : s.L.NeBot :=
  (map_neBot_iff Cast.n).mp (s.large.symm ▸ (inferInstance : (atTop : Filter ℕ).NeBot))

lemma showtime {P : G.Cast F V → Prop} (h : ∀ᶠ c in s.L, P c) :
    ∀ᶠ n in atTop, ∃ c, c.n = n ∧ P c := by
  rw [← s.large, eventually_map]
  filter_upwards [h] with c hc
  exact ⟨c, rfl, hc⟩

abbrev Plays {X : Type} [Alphabet X] :=
  TracksLimit s.L (fun c => F.unit c.n) (fun c => c.act (X := X))

theorem plays_act {X : Type} [Alphabet X] (x : G X) :
    s.Plays x (fun c => c.act x) :=
  presage_act x

variable [Wires V] [∀ R, Space (V R)] [∀ R, WSpace (V R)]

structure FiniteCompatibility (sheet : ∀ (n : ℕ) (X : Type) [Alphabet X], ℝ → V (F.page n X)) :
    Prop where
  picture (X : Type) [Alphabet X] :
    Picture s.L (fun c => F.unit c.n) (fun c => c.act (X := X))
  tile (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) :
    s.Plays (G.tile X t) (fun c => sheet c.n X t)
  gate {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) {x : G X}
      {a : ∀ c : G.Cast F V, V (F.page c.n X)} (ha : s.Plays x a) :
    s.Plays (run e x) (fun c => run (F.mapG c.n e) (a c))
  prod {X Y : Type} [Alphabet X] [Alphabet Y] {x : G X} {y : G Y}
      {a : ∀ c : G.Cast F V, V (F.page c.n X)} {b : ∀ c : G.Cast F V, V (F.page c.n Y)}
      (ha : s.Plays x a) (hb : s.Plays y b) :
    s.Plays (x ⊠ y) (fun c => run (F.zipG c.n X Y) (a c ⊠ b c))

namespace FiniteCompatibility

variable {s} {sheet : ∀ (n : ℕ) (X : Type) [Alphabet X], ℝ → V (F.page n X)}
    {X : Type} [Alphabet X] {x y : G X}
    {a b : ∀ c : G.Cast F V, V (F.page c.n X)}

lemma dist_lim (h : s.FiniteCompatibility sheet) (ha : s.Plays x a) (hb : s.Plays y b) :
    Tendsto (fun c => dist (a c) (b c) / F.unit c.n) s.L (𝓝 (dist x y)) :=
  (h.picture X).dist_lim ha hb

lemma dist_act (h : s.FiniteCompatibility sheet) (x y : G X) :
    Tendsto (fun c => dist (c.act x) (c.act y) / F.unit c.n) s.L (𝓝 (dist x y)) :=
  (h.picture X).dist_act x y

lemma chord_lim (h : s.FiniteCompatibility sheet) (ha : s.Plays x a) (hb : s.Plays y b) (t : I) :
    s.Plays (chord x y t) (fun c => chord (a c) (b c) t) :=
  (h.picture X).chord_lim ha hb t

end FiniteCompatibility
end Season
end OAI.NumberTheory.Transcendence.PeriodBounds.Glow
