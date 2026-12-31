module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CrossPlugs
import OAI.NumberTheory.Langlands.LatticeModifications.GlassDuet

/-!
# Cartesian product of box hulls
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open CategoryTheory.Langlands

/-- Tail cap means playing below the polynomial model melody. -/
private lemma below_iff {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {x : ℝ → A} (t : Track x) (n) {r} (hr : 0 ≤ r) :
    t.toMelody.Below (Melody.anthem n r hr) ↔ ∀ h, TailLE (x h) ⊥ (cap n r h) := by
  constructor
  · intro b h s hs
    rw [clip, t.slide h hs.le, ← t.tune, ← t.tune]
    have le := sub_le_self h hs.le
    refine (b le).trans ((Melody.tune_sub_le _ le).trans_eq ?_)
    rw [sub_sub_cancel]
    rfl
  · intro b
    refine Melody.below (fun _ => Melody.anthem_right n hr) ?_
    intro l h lt
    have c := b h (h-l) (sub_pos.mpr lt)
    rw [clip, t.slide h (sub_nonneg.mpr lt.le), sub_sub_cancel] at c
    rw [t.tune, t.tune]
    exact c

private lemma cap_sign (n) {r} (h : 0 ≤ cap n r 1) : 0 ≤ r := by
  rw [cap, ite_eq_right (not_le.mpr zero_lt_one)] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

open Capsule Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}
  {Y Z : I → Type} [U.CI]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {S : Set (Σ i, X i)} {T : Set (Σ i, Y i)} {R : Set (Σ i, Z i)}
  {e : Aerial.Pairing x.aerial y.aerial z.aerial}
  {hx : x.Valid U} {hy : y.Valid U} {v : Viewport U}

/-- Coupled budget by duet comparison: duo of model melodies has
dimensions added and coefficients multiplied. Probe by pairing plugs. -/
lemma Hull.cross (rect : Rectangle x y z U e S T R)
    {f : ∀ i, X i → Y i → Z i}
    (pair : ∀ᶠ i in U.f, ∀ a b, ⟨i, a⟩ ∈ S → ⟨i, b⟩ ∈ T →
      ⟨i, f i a b⟩ ∈ R ∧ PairCut (x := x) (y := y) (z := z) e i a b (f i a b))
    (hz : z.Valid U)
    {m n r s p q}
    (a : Hull x hx v S m r p) (b : Hull y hy v T n s q) :
    Hull z hz v R (m+n) (r*s) (fun h => Set.image2 (plug f) (p h) (q h)) := by
  choose A a1 a2 a3 using a
  choose B b1 b2 b3 using b
  have ta : Track A := Surface.track _ a1
  have tb : Track B := Surface.track _ b1
  have hr := cap_sign _ (a2 1).nonneg
  have hs := cap_sign _ (b2 1).nonneg
  have tc := e.track_duo ta tb
  have cost : ∀ h, TailLE (e.duo A B h) ⊥ (cap (m+n) (r*s) h) := by
    apply (below_iff tc _ (mul_nonneg hr hs)).mp
    intro l h le
    have tune k : tc.toMelody.tune k = ta.toMelody.duo tb.toMelody k := by
      rw [tc.tune, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]
      exact e.rk_duo ta tb k
    rw [tune, tune, ← Melody.duo_anthem m n hr hs, ← Melody.duo_anthem m n hr hs]
    exact Melody.duo_below ((below_iff ta m hr).mpr a2) ((below_iff tb n hs).mpr b2) le
  intro h
  refine ⟨_, ?_, cost h, fun hh => ?_⟩
  · rcases le_total h 0 with hh | hh
    · rw [tc.silence hh]
      exact Surface.forms_free _ (fun _ _ => hh)
    · rw [e.duo_nonneg hh]
      exact rect.sell hz hh (ta.film hh le_rfl) (a1 h) (tb.film hh le_rfl) (b1 h)
  · rw [e.duo_nonneg hh.le]
    exact plug_chimes pair rect.mass hh.le (ta.film hh.le le_rfl) (a1 h)
      (tb.film hh.le le_rfl) (b1 h) (a3 h hh) (b3 h hh)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
