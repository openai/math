module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Sensor

/-!
# Price plates for mixed slots

Restrict joint tent sensors to one anchored label and offset set,
with the same tuner technology as in ordinary Pressure.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign

namespace Piece

open AlgebraicGeometry.Langlands

variable (w) (s : w.Face) {z : w.Tags}
    {A : Type} [NormedCommRing A] [NormedAlgebra l.field.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid l.field.K A] [Nontrivial A]
    (x : (w.scene s z).Path A)

abbrev path (b : w.B) : ((w.rise b).scene (s b) (z b)).Path A where
  tune := fun j => x.tune ⟨b, j⟩
  strings y := w.restrict s b (x.strings y)
  match_strings y j := x.match_strings y ⟨b, j⟩

lemma harbor {r n} (h : x.Harbor r n) (b) :
    (w.path s x b).Harbor r n :=
  ⟨h.nonneg, fun j => h.balanced (w.panel s b j), fun j => h.pole (w.panel s b j),
     fun j => h.dock ⟨b, j⟩⟩

lemma current (y) : x.current (w.lens s).w y =
    ∑ b, (w.path s x b).current (w.rim s b) y := by
  unfold Path.current
  simp_rw [Fintype.sum_sigma]
  rfl

end Piece

namespace Trial
open Gale Sweep

variable (a : Trial w) (s : w.Face)

/-- Pressure plate certificate to tolerance ε. -/
def Plate {i} (rain : a.Pose i → ℝ) (n : ℕ) (ε : ℝ) (x : a.Pose i)
    (u : (a.scene s i).Strings → ℝ) :=
  (a.scene s i).Print (w.lens s).w (w.lens s).b u n ε ∧
  ∀ z, (a.scene s i).Bounded z n →
    |u z + (w.lens s).V (a.rep s z) - rain (a.put s x z)| ≤ ε

lemma Plate.weaken {a : Trial w} {s i} {rain : a.Pose i → ℝ} {n m ε δ x u}
    (h : a.Plate s rain n ε x u) (le : m ≤ n) (le' : ε ≤ δ) :
    a.Plate s rain m δ x u :=
  ⟨Print.weaken h.1 le le', fun z hz => (h.2 z (hz.weaken (by exact_mod_cast le))).trans le'⟩

/-- Printout supply expected from the sweep. -/
def Prints {i} (n : ℕ) (ε : ℝ) (rain : a.Pose i → ℝ) : Prop :=
  ∀ x, a.Open n x → ∃ u, a.Plate s rain n ε x u

lemma Prints.weaken {a : Trial w} {s i} {rain : a.Pose i → ℝ} {n m ε δ}
    (h : a.Prints s n ε rain) (le : m ≤ n) (le' : ε ≤ δ) : a.Prints s m δ rain :=
  fun x hx => (h x (hx.mono le)).imp fun _ hp => hp.weaken le le'

/-- At an epoch, tuning data in every block. -/
structure Rack (i : a.I) (P : ℝ) (N : ℕ) where
  cap : w.B → ℝ
  fee : w.B → ℕ
  depth : w.B → ℝ
  small b : cap b ≤ P
  free b : fee b ≤ N
  complete : a.Complete i
  close b (z : (a.scene s i).Strings) : CrossNear (.const (depth b)) (a.rep s z) z
  tune b : Tuned ((a.watch s b).sees i) (w.views s b) (w.volt s b) (w.rim s b)
    (weight a b) 1 (cap b) (fee b) (depth b)

lemma rack [TuningAPI] (t : w.Tuned) (H : ℝ) (n : ℕ) :
    ∃ P ≥ H, ∃ N ≥ n, ∀ᶠ i in a.U.f, Nonempty (a.Rack s i P N) := by
  choose cap _ fee _ depth h using fun b => (a.trained s t b).tuned
  obtain ⟨P, p, small⟩ := ((eventually_ge_atTop H).and
    (eventually_all.mpr fun b => eventually_ge_atTop (cap b))).exists
  obtain ⟨N, le, free⟩ := ((eventually_ge_atTop n).and
    (eventually_all.mpr fun b => eventually_ge_atTop (fee b))).exists
  refine ⟨P, p, N, le, ?_⟩
  filter_upwards [a.complete t, eventually_all.mpr fun b => a.close s (depth b),
    eventually_all.mpr h] with i c g t
  exact ⟨⟨cap, fee, depth, small, free, c, g, fun b => (t b).some⟩⟩

namespace Rack
variable {a : Trial w} {s : w.Face} {i : a.I} {P : ℝ} {N : ℕ}
  (r : a.Rack s i P N)

def tent : Tent a i where
  camp b := (r.tune b).camp
  lift b := (r.tune b).lift
  through b := (r.tune b).through

lemma good : r.tent.Good P N :=
  fun b => (r.tune b).good.mono (r.small b) (r.free b)

variable (x : a.Pose i)

lemma shift (z) : charge a (r.tent.volt (a.put s x z)) = (w.lens s).V (a.rep s z) := by
  refine Finset.sum_congr rfl fun b _ => (r.tune b).shift ?_
  change CrossNear _ _ (w.restrict s b (a.strings s (a.put s x z)))
  rw [a.strings_put s r.complete]
  exact w.restrict_cross s (r.close b z) b

lemma accent (X : Sheet p) {y : (a.scene s i).Path X.A} {e} (he : e ≤ 1) (hy : y.Harbor e N) :
    ∃ ξ, r.tent.Accent X P (P*e) N (a.put s x ∘ y.strings) ξ ∧
      ∀ z, charge a (ξ z) = y.current (w.lens s).w z := by
  let f b z := a.put s x (y.strings z) b
  have offset (b z) : (f b z).offset = (x b).offset :=
    ((a.watch s b).sees i).offset_repose (w.views s b) _ _
  have label (b z) : (f b z).label = (x b).label :=
    ((a.watch s b).sees i).label_repose (w.views s b) _ _
  choose ξ h eq using fun b =>
    (r.tune b).arc X (f := f b) (fun z z' => by rw [label, label])
      (fun z z' => by rw [offset, offset])
      (w.path s y b) ⟨hy.nonneg, he⟩ (w.harbor s y hy b)
      (fun z => congrArg (w.restrict s b) (a.strings_put s r.complete x (y.strings z)))
  refine ⟨fun z b => ξ b z, fun b => (h b).mono (r.small b) ?_ le_rfl, fun z => ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hy.nonneg
    simpa using (r.tune b).budget.trans (r.small b)
  · rw [w.current s y]
    exact Finset.sum_congr rfl fun b _ => eq b z

lemma prints (hp : 0 ≤ P) {η rain} (v : r.tent.Sensor P N η rain) :
    a.Prints s N (η*P) rain := by
  intro x hx
  have allow {z} (hz : (a.scene s i).Bounded z N) : Allows a N (a.put s x z) :=
    fun b => (a.open_put s r.complete hx hz b).mark
  refine ⟨fun z => v.u (a.put s x z), ?_, ?_⟩
  · intro A _ _ _ _ _ _ ha y e he hy hb
    obtain ⟨ξ, accent, eq⟩ := r.accent x (Sheet.of A) he hy
    have range : P * e ∈ Set.Icc 0 P :=
      ⟨mul_nonneg hp hy.nonneg, mul_le_of_le_one_right hp he⟩
    obtain ⟨g, good, err⟩ := v.arc _ range accent fun z => allow (hb z)
    simp_rw [← eq, mul_assoc]
    exact ⟨g, good ha, err⟩
  · intro z hz
    rw [← r.shift x]
    exact v.estimate (allow hz)

end Rack
end Trial

namespace Audition
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {a : Trial w} (x : Audition a f)

/-- Uniform price plate supply. -/
def Scanner :=
  ∀ (s : w.Face) H, 0 < H →
    ∀ (n : ℕ) (ε), 0 < ε →
      ∀ α ∈ Set.Ioc 0 (1/4), ∀ᶠ i in a.U.f, ∀ T,
        a.Prints s n ε (x.capsule.scan i (a.W i) H α T)

lemma scanner [Gale.TuningAPI] (t : w.Tuned) (h : Sweep.Sensors x) : x.Scanner := by
  intro s H hH n ε he α hα
  obtain ⟨P, p, N, le, r⟩ := a.rack s t H n
  have pos := hH.trans_le p
  filter_upwards [r, h H P N hH p (ε/P) (by positivity) _ hα] with i ⟨r⟩ hi T
  obtain ⟨v⟩ := hi T r.tent r.good
  exact (r.prints pos.le v).weaken le (div_mul_cancel₀ ε pos.ne').le

end Audition
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
