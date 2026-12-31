module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Warm
public import OAI.NumberTheory.Langlands.WeightMonodromy.Meter

/-!
# Linear readings from through-guards

`Flame` aliases `Glow` from Jets for local convenience methods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticIntersections

open EN MT Analysis.Langlands.Square Filter

variable {B : Bank} {R S : Type} [AddCommGroup R] [AddCommGroup S]

abbrev Flame (m : Model B) (s : Cut) (H : ℝ) (x : Ω → R) :=
  m.Glow s H x

variable {m : Model B} {x y : Ω → R} {H : ℝ} {s t : Cut}

namespace Flame

lemma map (h : Flame m s H x) (e : R →+ S) :
    Flame m s H (fun a => e (x a)) :=
  ⟨h.low.map _,fun p => h.read (p.comp e)⟩

variable [Meter B]

lemma const (c : R) : Flame m s H (fun _ => c) :=
  ⟨m.tap_const .., fun _ => m.read_const ..⟩

lemma zero : Flame m s H (0 : Ω → R) := const _

lemma add (hx : Flame m s H x) (hy : Flame m s H y) : Flame m s H (x+y) := by
  refine ⟨Warm.add hx.low hy.low, ?_⟩
  intro A _ _ p
  simp only [Pi.add_apply,map_add]
  exact (hx.read p).add (hy.read p)

omit [Meter B] in
lemma neg (hx : Flame m s H x) : Flame m s H (-x) :=
  hx.map (-(AddMonoidHom.id _))

lemma sub (hx : Flame m s H x) (hy : Flame m s H y) : Flame m s H (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma through {z} (hxy : Flame m s H (x-y)) (hyz : Flame m s H (y-z)) :
    Flame m s H (x-z) :=
  sub_add_sub_cancel x y z ▸ hxy.add hyz

lemma left (h : Flame m s H (x+y)) (hy : Flame m s H y) :
    Flame m s H x :=
  add_sub_cancel_right x y ▸ h.sub hy

lemma sum {ι : Type*} {I : Finset ι} {x : ι → Ω → R}
    (h : ∀ i ∈ I, Flame m s H (x i)) :
    Flame m s H (∑ i ∈ I, x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Flame.zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma weaken {h} (hx : Flame m s H x)
    (hs : MeasurableSet s) (hh : h ≤ H) :
    Flame m s h x :=
  ⟨hx.low, fun p => (hx.read p).mono (B.screen_mono _ hs hh)⟩

lemma narrow_ae (hx : Flame m s H x)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : t ≤ᵐ[ω] s) (hH : 0 ≤ H) :
    Flame m t H x := by
  refine ⟨hx.low, fun p => (hx.read p).mono (B.shade_mono _ (reg_patch ht _) (reg_patch hs _) ?_)⟩
  filter_upwards [he] with a ha
  change a ∈ t → a ∈ s at ha
  by_cases hat : a ∈ t
  · simp [patch,hat,ha hat]
  rw [patch,Set.indicator_of_notMem hat]
  exact Set.indicator_nonneg (fun _ _ => hH) _

lemma narrow (hx : Flame m s H x)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : t ⊆ s) (hH : 0 ≤ H) :
    Flame m t H x :=
  hx.narrow_ae hs ht (Eventually.of_forall (fun _ h => he h)) hH

lemma union (fx : Flame m s H x) (gx : Flame m t H x)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hH : 0 ≤ H) :
    Flame m (s ∪ t) H x := by
  refine ⟨fx.low, ?_⟩
  intro A _ _ p
  have h : patch (s ∪ t) H = patch s H ⊔ patch t H := by
    funext a
    by_cases h : a ∈ s <;> by_cases h' : a ∈ t <;> simp [patch,h,h',hH]
  rw [Bank.screen,h]
  exact TapAPI.read_sup (reg_patch hs _) (reg_patch ht _) (fx.read p) (gx.read p)

lemma of_patch (hx : m.Tap (patch s H) x)
    (hs : MeasurableSet s) (hH : 0 ≤ H) :
    Flame m s H x :=
  ⟨hx.mono (reg_patch hs _) (reg_const _) (Eventually.of_forall
    (Set.indicator_nonneg (fun _ _ => hH))),fun {A} _ _ p => hx.read (labOf A) p⟩

lemma off (hx : m.TypeOn s x)
    (hs : MeasurableSet s) (hH : 0 ≤ H) :
    Flame m sᶜ H x := of_patch (hx H hH) hs.compl hH

lemma fill (fx : Flame m s H x) (hs : MeasurableSet s) (hH : 0 ≤ H)
    (hx : m.TypeOn s x) :
    Flame m Set.univ H x :=
  Set.union_compl_self s ▸ fx.union (off hx hs hH) hs hs.compl hH

lemma of_read [Finite R] (hs : MeasurableSet s) (hH : 0 ≤ H)
    (hx : m.Read (B.screen (labOf R) s H) x) :
    Flame m s H x := by
  refine ⟨Model.Read.tap (IsTap.const _) (hx.mono ?_), ?_⟩
  · rw [B.shade_const]
    exact B.c_zero_le_screen _ hs hH
  exact fun {A} _ _ p => hx.comp (q := B.screen (labOf A) s H) p
    (B.shade_additive (labOf R) (labOf A) (reg_patch hs H) p)

lemma of_clear [Finite R] (hx : m.Clear s x) (hs : MeasurableSet s) (hH : 0 ≤ H) :
    Flame m s H x :=
  of_read hs hH (hx H hH)

private lemma warm_finite [Finite R] (hx : Flame m Set.univ H x) :
    Warm m H x := by
  have h := hx.read (AddMonoidHom.id R)
  rw [Bank.screen,patch,Set.indicator_univ] at h
  exact h.tap (IsTap.const _)

end Flame

variable [Meter B]

lemma Warm.flame (hx : Warm m H x) (hs : MeasurableSet s) (hH : 0 ≤ H) :
    Flame m s H x := by
  refine Flame.of_patch ?_ hs hH
  apply hx.mono (reg_const _) (reg_patch hs _)
  apply Eventually.of_forall; intro a
  by_cases ha : a ∈ s <;> simp [patch, ha, hH]

/-- Flame through finite additive quotients suffices. -/
class Reflect (R : Type) [AddCommGroup R] : Prop where
  recover {B : Bank} [Meter B] {m : Model B} {x : Ω → R} {H : ℝ} :
    Flame m Set.univ H x → Warm m H x

lemma Flame.warm [Reflect R] (hx : Flame m Set.univ H x) : Warm m H x :=
  Reflect.recover hx

instance (priority := low) [Finite R] : Reflect R := ⟨Flame.warm_finite⟩

open NumberField

instance (K : GField) : Reflect (𝓞 K) := by
  constructor
  intro B _ m x H h
  have : Finite (Set.range x) := h.low.cyl.finite_range
  have : Finite (K →+* ℂ) := Finite.of_injective RingHom.toRatAlgHom
    (fun _ _ h => congrArg AlgHom.toRingHom h)
  obtain ⟨r,hr⟩ := (Set.finite_range
    (fun z : Set.range x × (K →+* ℂ) => ‖z.2 (algebraMap _ K z.1.val)‖)).bddAbove
  have hs a : SmallAt (x a) r := fun σ => hr ⟨(⟨_,a,rfl⟩,σ),rfl⟩
  let i : ℕ+ := ⟨⌈r+r⌉₊+1, Nat.succ_pos _⟩
  have hi : r+r < ((i:ℕ):ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  exact (h.map (OKMod.mk K i).toAddMonoidHom).warm_finite.decode
    (fun a b => (hs a).red_sep (hs b) hi)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
