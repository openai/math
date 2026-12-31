module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft

/-!
# Estimates after escape at long width

A low pose is replaced (`Updraft`) by one anchored on a unary string.
Its bar-price is low at that anchor and through a unit prefix the
spirit tracer has the corresponding lower bound. More precisely, we
have the lower bound at *all* bounded strings of its spirit; start
the tracer at the unit prefix. Compare to translated bar-prices at
other strings (all on this new label and offset) to error small
relative to width. The two error scales are important.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots} {L : Lens C}
  {β : I → ℝ} {ω : Arrays S a.slots} {H : ℝ} {s : Skyfall r U a ω β H}

namespace Skyfall

def bill (L : Lens C) {C' : Scene Q l.field} (u : C'.Strings → ℝ) z :=
  u z + L.V (C'.rep C z)

structure Sample (s : Skyfall r U a ω β H)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (L : Lens C)
    (b K : ℝ) (m : ℕ) (x : C.Strings)
    (n : ℕ) (ε : ℝ) (i : I) (X : r.poses a i)
    (u : (w.scene i).Strings → ℝ) : Prop where
  allows : r.Allows a m i X
  prints : (w.scene i).Print L.w L.b u n ε
  low : ∃ y ∈ C.crossBall (w.scene i) x 1, bill L u y ≤ K
  floor (y : _) : (w.scene i).Bounded y n →
    (w.scene i).morale y = C.morale x → 0 ≤ bill L u y
  price (y : _) : (w.scene i).Bounded y n →
    s.rain i (w.put hv X y) ≤ β i * (b + ε) + bill L u y

variable {i : I} {X X₀ : r.poses a i} {b K d : ℝ} {m : ℕ} {x : C.Strings}
  {n : ℕ} {ε : ℝ} {u : (w.scene i).Strings → ℝ}

lemma Sample.weaken (h : s.Sample w hv L b K m x n ε i X u)
    {n' ε'} (hn : n' ≤ n) (he : ε ≤ ε') :
    s.Sample w hv L b K m x n' ε' i X u where
  allows := h.allows
  prints := Print.weaken h.prints hn he
  low := h.low
  floor y hy := h.floor y (hy.weaken (by exact_mod_cast hn))
  price y hy := by
    apply (h.price y (hy.weaken (by exact_mod_cast hn))).trans
    have := s.width_pos i
    gcongr

variable {p₀ p₁ e c : ℝ} {b₀ h N : ℕ} {j : B}
    {t : Tuned (w.sees i) hv L.V L.w ω L.b p₀ b₀ d}
    {f : Forecast (r.v i) a.slots (s.rain i) (r.AllowsMark a N i) ω (β i * H) p₁ e N}

private lemma up_high (pl : Plate L X t f)
    {g} (up : f.Up (hv.index j) (w.view.side j) m h c X₀ X g) :
    bill L pl.sweep (w.strings hv i X) ≤ g + c := by
  rw [bill, pl.sweep_eq]
  exact up.high pl.good (by rw [t.through,w.put_strings])

private lemma up_low (pl : Plate L X t f)
    {g} (up : f.Up (hv.index j) (w.view.side j) m h c X₀ X g)
    (allowed : r.Allows a h i X)
    {y} (hy : (w.scene i).Bounded y h)
    (hm : (w.scene i).morale y = (w.scene i).morale (w.strings hv i X)) :
    g - c ≤ bill L pl.sweep y := by
  rw [bill, pl.sweep_eq]
  refine up.low pl.good ?_ ?_ ?_ ?_ <;> rw [t.through]
  · exact (w.allows_put hv pl.complete allowed hy).tier
  · exact (w.sees i).label_repose hv X y
  · exact (w.sees i).offset_repose hv X y
  · rw [← (w.sees i).morale_strings hv, ← (w.sees i).morale_strings hv]
    change (w.scene i).morale (w.strings hv i _) _ = _
    rw [w.strings_put hv pl.complete]
    exact congrFun hm j

lemma sample_of_up (pl : Plate L X t f)
    {g} (up : f.Up (hv.index j) (w.view.side j) m h c X₀ X g)
    (cross : CrossNear (.const 1) x (w.strings hv i X))
    (mh : m ≤ h) (nh : n ≤ h) (nN : n ≤ N) (cp : 0 < c)
    (steep : e * b₀ ≤ ε) (slack : e * (2*H) ≤ ε)
    (low : s.rain i X₀ ≤ β i * b) :
    ∃ u, s.Sample w hv L b (2*c) m x n ε i X u := by
  let u y := pl.sweep y + (c - g)
  have eqb y : bill L u y = bill L pl.sweep y + (c-g) := by
    unfold bill u
    ring
  have ha : r.Allows a m i X := ⟨up.tier,pl.allows.inside⟩
  refine ⟨u,ha,Print.shift (Print.weaken pl.print_sweep nN steep) _,⟨_,cross,?_⟩,?_,?_⟩
  · rw [eqb]
    linarith only [up_high pl up]
  · intro y hy hspirit
    rw [eqb]
    have z := up_low pl up (ha.mono mh) (hy.weaken (by exact_mod_cast nh))
      (hspirit.trans (cross.morale one_pos))
    linarith only [z]
  · intro y hy
    rw [eqb]
    have z : -(e * (β i * H)) ≤ bill L pl.sweep y - s.rain i (w.put hv X y) :=
      (abs_le.mp (pl.estimate y (hy.weaken (by exact_mod_cast nN)))).1
    linarith only [z,cp,low,up.input,mul_le_mul_of_nonneg_left slack (s.width_pos i).le]

/-- One sequence of sweeps, simultaneously through all fixed tiers. -/
structure Coast (s : Skyfall r U a ω β H)
    (w : Watcher r.v Q) (hv : w.view.Views a.slots) (L : Lens C) (b : ℝ) where
  x : C.Strings
  K : ℝ
  m : ℕ
  site : ∀ i, r.poses a i
  u : ∀ i, (w.scene i).Strings → ℝ
  sample (n : ℕ) (ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, s.Sample w hv L b K m x n ε i (site i) (u i)

lemma coastline [U.CI] (seed : ∀ i, r.poses a i)
    (h : ∀ n ε, 0 < ε → ∀ᶠ i in U.f,
      ∃ X u, s.Sample w hv L b K m x n ε i X u) :
    Nonempty (s.Coast w hv L b) := by
  let : ∀ i, Nonempty (r.poses a i) := fun i => ⟨seed i⟩
  let J i := r.poses a i × ((w.scene i).Strings → ℝ)
  have q (n ε) (he : 0 < ε) : ∀ᶠ i in U.f,
      ∃ z : J i, s.Sample w hv L b K m x n ε i z.1 z.2 := by
    filter_upwards [h n ε he] with i hi
    obtain ⟨X,u,hu⟩ := hi
    exact ⟨(X,u),hu⟩
  obtain ⟨z,p⟩ := refine_plate
    (fun n ε i (z : J i) => s.Sample w hv L b K m x n ε i z.1 z.2)
    (fun h => h.weaken) q
  exact ⟨⟨x,K,m,fun i => (z i).1,fun i => (z i).2,p⟩⟩

end Skyfall
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
