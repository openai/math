module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Geodesics
public import OAI.Analysis.QuasiAdditive

/-!
# Morphisms of limit states

A map of label sets induces a relation between limit states when its normalized
defect vanishes. The quasi-additivity of the map gives the composition law.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {s : Scale ι}

theorem Thin.eval_shannon {X Y : ι → Type} [∀ i, Alphabet (X i)] {f : ∀ i, X i → Y i}
    (h : s.Thin f) : s.eval (fun i => shannon (f i)) = 0 := by
  apply le_antisymm
  · rw [← h.eval]
    exact s.eval_mono (Eventually.of_forall fun _ => shannon_le_range ..)
  · exact s.eval_nonneg (Eventually.of_forall fun _ => shannon_nonneg ..)

namespace QuasiAdditive

variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*} {W : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]

theorem addEquiv (e : ∀ i, X i ≃+ Y i) : s.QuasiAdditive (fun i x => e i x) :=
  .of_additive fun i => _root_.map_add (e i)

theorem addHom (f : ∀ i, X i →+ Y i) : s.QuasiAdditive (fun i x => f i x) :=
  .of_additive fun i => _root_.map_add (f i)

theorem fst : s.QuasiAdditive (fun i (p : X i × Y i) => p.1) := .of_additive fun _ _ _ => rfl

theorem snd : s.QuasiAdditive (fun i (p : X i × Y i) => p.2) := .of_additive fun _ _ _ => rfl

theorem inl : s.QuasiAdditive (fun i (x : X i) => (x, (0:Y i))) := id.pair .zero

theorem inr : s.QuasiAdditive (fun i (y : Y i) => ((0:X i), y)) := zero.pair .id

theorem row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) :
    s.QuasiAdditive (fun i (p : X i × Y i) => f i p.1 + g i p.2) :=
  (hf.comp .fst).add (hg.comp .snd)

theorem prod {f : ∀ i, X i → Z i} {g : ∀ i, Y i → W i}
    (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) :
    s.QuasiAdditive (fun i => Prod.map (f i) (g i)) :=
  (hf.comp .fst).pair (hg.comp .snd)

end QuasiAdditive
end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (Z i)]

theorem defect_zero (x : StateFamily B X) (z : StateFamily B Z) :
    defect (fun _ _ => 0) x z = 0 := by
  simp [defect, StateSpace.defect_zero]

theorem defect_row (f : ∀ i, X i → Z i) (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack x y) z ≤
      defect f x z + defect g y z := by
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_row ..)

theorem defect_pack_snd (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i (p : X i × Y i) => g i p.2) (pack x y) z = defect g y z := by
  simp only [defect, pack]
  refine B.eval_congr (Eventually.of_forall fun i => ?_)
  rw [← Circuit.run_swap, StateSpace.defect_run]
  exact StateSpace.defect_pack_src (g i) (y i) (x i) (z i)

theorem defect_add (f g : ∀ i, X i → Z i) (x : StateFamily B X) {z : StateFamily B Z}
    (hz : D z z = 0) :
    defect (fun i p => f i p + g i p) x z ≤ defect f x z + defect g x z := by
  nth_rw 1 [← add_zero (defect f x z + defect g x z), ← hz]
  simp only [D, defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_add ..)

variable [∀ i, AddCommGroup (Y i)]

theorem defect_col (f : ∀ i, X i → Y i) (g : ∀ i, X i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect (fun i p => (f i p, g i p)) x (pack y z) ≤ defect f x y + defect g x z := by
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.defect_col ..)

variable [∀ i, AddCommGroup (X i)]

variable {x : StateFamily B X} {y : StateFamily B Y} {z : StateFamily B Z}

private theorem defect_le_near {f g : ∀ i, X i → Y i} (h : B.Near f g)
    (hx : x.Bounded) (hy : y.Bounded) :
    defect f x y ≤ defect g x y := by
  let := x.alphabet
  obtain ⟨l, u, hx, hy⟩ := hx.pair hy
  have r : defect f x y ≤ defect g x y +
      B.eval (fun i => (8 * (u-l)) * shannon (fun p => f i p - g i p)) := by
    simp only [defect, ← Scale.eval_add]
    exact B.eval_mono ((hx.and hy).mono fun _ hc =>
      StateSpace.defect_le_perturb _ _ hc.1.lower hc.2.upper hc.1.ordered)
  rwa [Scale.eval_const_mul, h.thin_sub.eval_shannon, mul_zero, add_zero] at r

theorem defect_near {f g : ∀ i, X i → Y i} (h : B.Near f g)
    (hx : x.Bounded) (hy : y.Bounded) :
    defect f x y = defect g x y :=
  le_antisymm (defect_le_near h hx hy) (defect_le_near h.symm hx hy)

/-- StateFamily defect composition. QuasiAdditive-additivity required only on second map. -/
theorem defect_comp (f : ∀ i, X i → Y i) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) :
    defect (fun i p => g i (f i p)) x z ≤ defect f x y + defect g y z := by
  let err (i : _) (p : X i × Y i) := g i (f i p.1) + g i (p.2 - f i p.1)
  have hn : B.Near err (fun i p => g i p.2) :=
    (hg.map_add (fun i (p : X i × Y i) => f i p.1)
      (fun i p => p.2 - f i p.1)).symm.congr_right (by simp)
  rw [← defect_pack_snd g x y z, ← defect_near hn (hx.pack hy) hz]
  simp only [defect, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun i =>
    StateSpace.defect_triangle (f i) (g i) (fun p => g i (f i p)) (x i) (y i) (z i))

variable {x' : StateFamily B X} {y' : StateFamily B Y} {f : ∀ i, X i → Y i}

private theorem defect_le_equivalent (hf : B.QuasiAdditive f)
    (hx : x.Equivalent x') (hy : y.Equivalent y')
    (bx : x.Bounded) (bx' : x'.Bounded) (by1 : y.Bounded) (by2 : y'.Bounded) :
    defect f x y ≤ defect f x' y' := by
  have h₁ := defect_comp (fun _ => id) hf bx bx' by1
  have h₂ := defect_comp f (g := fun _ => id) .id bx' by2 by1
  rw [← D, hx.ge, zero_add] at h₁
  rw [← D, hy.le, add_zero] at h₂
  exact h₁.trans h₂

theorem defect_equivalent (hf : B.QuasiAdditive f)
    (hx : x.Equivalent x') (hy : y.Equivalent y')
    (bx : x.Bounded) (bx' : x'.Bounded) (by1 : y.Bounded) (by2 : y'.Bounded) :
    defect f x y = defect f x' y' :=
  le_antisymm (defect_le_equivalent hf hx hy bx bx' by1 by2)
    (defect_le_equivalent hf hx.symm hy.symm bx' bx by2 by1)

theorem Admissible.of_equivalent (hx : x.Admissible) (bx' : x'.Bounded) (h : x'.Equivalent x) : x'.Admissible :=
  ⟨bx', (h.trans h.symm).le,
    (defect_equivalent Scale.QuasiAdditive.id.neg h h bx' hx.bounded bx' hx.bounded).trans hx.self_neg⟩

variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]

theorem Represents.defect_eq {a : LimitState B X} {b : LimitState B Y} (hx : x.Represents a) (hy : y.Represents b)
    (hf : B.QuasiAdditive f) :
    defect f x y = LimitState.defect f a b :=
  (defect_equivalent hf (hx.equivalent a.represents) (hy.equivalent b.represents) hx.live.bounded a.live_rep.bounded
    hy.live.bounded b.live_rep.bounded).trans (LimitState.defect_rep ..)

theorem Represents.of_equivalent {a : LimitState B X} (hx : x.Represents a) (bx' : x'.Bounded) (h : x'.Equivalent x) :
    x'.Represents a :=
  hx.congr (hx.live.of_equivalent bx' h) h

end StateFamily

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)] [∀ i, Alphabet (W i)]

variable {f : ∀ i, X i → Y i}

/-- Arrow on macroscopic objects: quasi-additive label map with zero defect. The
direction is that identity gives an arrow a→b iff b ≤ a. -/
structure Map (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : Prop where
  quasi : B.QuasiAdditive f
  vanishes : defect f a b = 0

theorem defect_near {g : ∀ i, X i → Y i} (h : B.Near f g) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = defect g a b := by
  rw [← defect_rep, ← defect_rep]
  exact StateFamily.defect_near h a.live_rep.bounded b.live_rep.bounded

theorem defect_zero (a : LimitState B X) (b : LimitState B Y) : defect (fun _ _ => 0) a b = 0 := by
  rw [← defect_rep, StateFamily.defect_zero]

theorem defect_comp (f : ∀ i, X i → Y i) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i p => g i (f i p)) a c ≤ defect f a b + defect g b c := by
  simp only [← defect_rep]
  exact StateFamily.defect_comp _ hg a.live_rep.bounded b.live_rep.bounded c.live_rep.bounded

theorem defect_add (f g : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => f i p + g i p) a b ≤ defect f a b + defect g a b := by
  simp only [← defect_rep]
  exact StateFamily.defect_add f g a.rep b.live_rep.D_self

theorem defect_row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c ≤
      defect f a c + defect g b c := by
  rw [← (a.represents.pack b.represents).defect_eq c.represents (hf.row hg), ← defect_rep, ← defect_rep]
  exact StateFamily.defect_row ..

theorem defect_col {g : ∀ i, X i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect (fun i p => (f i p, g i p)) a (pack b c) ≤ defect f a b + defect g a c := by
  rw [← a.represents.defect_eq (b.represents.pack c.represents) (hf.pair hg), ← defect_rep, ← defect_rep]
  exact StateFamily.defect_col ..

theorem defect_pack {f : ∀ i, X i → Z i} {g : ∀ i, Y i → W i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y)
    (c : LimitState B Z) (d : LimitState B W) :
    defect (fun i => Prod.map (f i) (g i)) (pack a b) (pack c d) =
      defect f a c + defect g b d := by
  rw [← (a.represents.pack b.represents).defect_eq (c.represents.pack d.represents) (hf.prod hg),
    ← defect_rep, ← defect_rep]
  exact StateFamily.defect_pack ..

theorem defect_shift (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    defect f (shift a s) (shift b s) = defect f a b := by
  rw [← (a.represents.shift s).defect_eq (b.represents.shift s) hf, ← defect_rep]
  exact StateFamily.defect_shift ..

theorem defect_geo (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) (t : I) :
    defect f (geo a a' t) (geo b b' t) ≤
      (1 - algebraMap ℝ _ t) * defect f a b + algebraMap ℝ _ t * defect f a' b' := by
  rw [← (a.represents.geo a'.represents t).defect_eq (b.represents.geo b'.represents t) hf, ← defect_rep,
    ← defect_rep]
  exact StateFamily.defect_geo ..

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}

theorem map_iff (hf : B.QuasiAdditive f) : Map f a b ↔ defect f a b = 0 :=
  ⟨Map.vanishes, fun h => ⟨hf, h⟩⟩

theorem map_of_nonpos (hf : B.QuasiAdditive f) (h : defect f a b ≤ 0) : Map f a b :=
  ⟨hf, le_antisymm h (defect_nonneg ..)⟩

@[simp] theorem map_id_iff : Map (fun _ => id) a a' ↔ a' ≤ a := by
  exact map_iff .id

@[simp] theorem map_id_iff' : Map (fun _ p => p) a a' ↔ a' ≤ a := map_id_iff

theorem map_of_le (h : a' ≤ a) : Map (fun _ => id) a a' := map_id_iff.mpr h

theorem map_self (a : LimitState B X) : Map (fun _ => id) a a := map_of_le le_rfl

theorem le_of_map_id (h : Map (fun _ => id) a a') : a' ≤ a := map_id_iff.mp h

theorem Map.of_near {g : ∀ i, X i → Y i} (hf : Map f a b) (h : B.Near f g) : Map g a b :=
  ⟨h.quasi hf.quasi, (defect_near h a b).symm.trans hf.vanishes⟩

theorem map_near {g : ∀ i, X i → Y i} (h : B.Near f g) : Map f a b ↔ Map g a b :=
  ⟨fun hf => hf.of_near h, fun hg => hg.of_near h.symm⟩

theorem Map.congr_eventually {g : ∀ i, X i → Y i}
    (hf : Map f a b) (h : ∀ᶠ i in B.U, ∀ p, f i p = g i p) : Map g a b :=
  hf.of_near (.of_eventually h)

theorem Map.congr {g : ∀ i, X i → Y i} (hf : Map f a b)
    (h : ∀ i p, f i p = g i p) : Map g a b :=
  hf.of_near (.of_forall h)

theorem Map.defect_comp_le {g : ∀ i, Y i → Z i} (hf : Map f a b) (hg : B.QuasiAdditive g)
    (c : LimitState B Z) :
    defect (fun i p => g i (f i p)) a c ≤ defect g b c := by
  simpa only [hf.vanishes, zero_add] using defect_comp f hg a b c

theorem Map.defect_precomp_le {g : ∀ i, Y i → Z i} (hg : Map g b c)
    (f : ∀ i, X i → Y i) (a : LimitState B X) :
    defect (fun i p => g i (f i p)) a c ≤ defect f a b := by
  simpa only [hg.vanishes, add_zero] using defect_comp f hg.quasi a b c

theorem Map.comp {g : ∀ i, Y i → Z i} (hg : Map g b c) (hf : Map f a b) :
    Map (fun i p => g i (f i p)) a c :=
  map_of_nonpos (hg.quasi.comp hf.quasi) ((hg.defect_precomp_le f a).trans_eq hf.vanishes)

theorem Map.mono_left (hf : Map f a b) (ha : a ≤ a') : Map f a' b :=
  hf.comp (map_of_le ha)

theorem Map.anti_right (hf : Map f a b) (hb : b' ≤ b) : Map f a b' :=
  (map_of_le hb).comp hf

theorem Map.weaken (hf : Map f a b) (ha : a ≤ a') (hb : b' ≤ b) : Map f a' b' :=
  (hf.mono_left ha).anti_right hb

@[simp] theorem Map.zero (a : LimitState B X) (b : LimitState B Y) : Map (fun _ _ => 0) a b :=
  ⟨.zero, defect_zero ..⟩

theorem map_thin (hf : B.Thin f) (a : LimitState B X) (b : LimitState B Y) : Map f a b :=
  (Map.zero a b).of_near (Scale.Thin.zero.near hf)

theorem map_neg_self (a : LimitState B X) : Map (fun _ p => -p) a a :=
  ⟨Scale.QuasiAdditive.id.neg, by rw [← defect_rep]; exact a.live_rep.self_neg⟩

private theorem defect_neg_le (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => -f i p) a b ≤ defect f a b :=
  (map_neg_self b).defect_precomp_le f a

@[simp] theorem defect_neg (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => -f i p) a b = defect f a b :=
  le_antisymm (defect_neg_le ..) (by simpa using defect_neg_le (fun i p => -f i p) a b)

theorem Map.neg (hf : Map f a b) : Map (fun i p => -f i p) a b :=
  (map_neg_self b).comp hf

@[simp] theorem map_neg_iff : Map (fun i p => -f i p) a b ↔ Map f a b :=
  ⟨fun h => h.neg.congr fun _ _ => neg_neg _, Map.neg⟩

theorem Map.add {g : ∀ i, X i → Y i} (hf : Map f a b) (hg : Map g a b) :
    Map (fun i p => f i p + g i p) a b :=
  map_of_nonpos (hf.quasi.add hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_add f g a b)

theorem Map.sub {g : ∀ i, X i → Y i} (hf : Map f a b) (hg : Map g a b) :
    Map (fun i p => f i p - g i p) a b := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Map.row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : Map f a c) (hg : Map g b c) :
    Map (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c :=
  map_of_nonpos (hf.quasi.row hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_row hf.quasi hg.quasi a b c)

theorem Map.pair {g : ∀ i, X i → Z i}
    (hf : Map f a b) (hg : Map g a c) :
    Map (fun i p => (f i p, g i p)) a (pack b c) :=
  map_of_nonpos (hf.quasi.pair hg.quasi)
    (by simpa [hf.vanishes, hg.vanishes] using defect_col hf.quasi hg.quasi a b c)

theorem map_inl (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ x => (x, 0)) a (pack a b) :=
  (map_self a).pair (Map.zero ..)

theorem map_inr (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ y => (0, y)) b (pack a b) :=
  (Map.zero ..).pair (map_self b)

theorem map_fst (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ => Prod.fst) (pack a b) a :=
  ((map_self a).row (Map.zero b a)).congr fun _ _ => add_zero _

theorem map_snd (a : LimitState B X) (b : LimitState B Y) :
    Map (fun _ => Prod.snd) (pack a b) b :=
  ((Map.zero a b).row (map_self b)).congr fun _ _ => zero_add _

theorem map_row_iff {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i} :
    Map (fun i (p : X i × Y i) => f i p.1 + g i p.2) (pack a b) c ↔
      Map f a c ∧ Map g b c :=
  ⟨fun h =>
    ⟨((h.comp (map_inl a b)).sub (map_thin (.const fun i => g i 0) a c)).congr
        fun _ _ => add_sub_cancel_right ..,
      ((h.comp (map_inr a b)).sub (map_thin (.const fun i => f i 0) b c)).congr
        fun _ _ => add_sub_cancel_left ..⟩,
    fun ⟨hf, hg⟩ => hf.row hg⟩

theorem map_from_pack {h : ∀ i, X i × Y i → Z i} (hh : B.QuasiAdditive h) :
    Map h (pack a b) c ↔ Map (fun i x => h i (x, 0)) a c ∧ Map (fun i y => h i (0, y)) b c := by
  rw [← map_row_iff]
  have := hh.map_add (fun i (p : X i × Y i) => (p.1, 0)) (fun _ p => (0, p.2))
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at this
  exact map_near this

theorem map_to_pack {h : ∀ i, X i → Y i × Z i} :
    Map h a (pack b c) ↔ Map (fun i x => (h i x).1) a b ∧ Map (fun i x => (h i x).2) a c :=
  ⟨fun hh => ⟨(map_fst b c).comp hh, (map_snd b c).comp hh⟩, fun hh => hh.1.pair hh.2⟩

theorem Map.prod {g : ∀ i, Z i → W i} {d : LimitState B W}
    (hf : Map f a b) (hg : Map g c d) :
    Map (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) :=
  (hf.comp (map_fst a c)).pair (hg.comp (map_snd a c))

theorem map_prod_iff {g : ∀ i, Z i → W i} {d : LimitState B W} :
    Map (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) ↔
      Map f a b ∧ Map g c d :=
  ⟨fun h => ⟨(map_to_pack.mp h).1.comp (map_inl a c),
              (map_to_pack.mp h).2.comp (map_inr a c)⟩,
    fun h => h.1.prod h.2⟩

theorem Map.shift (hf : Map f a b) (s : ℝ) : Map f (shift a s) (shift b s) :=
  ⟨hf.quasi, (defect_shift hf.quasi a b s).trans hf.vanishes⟩

@[simp] theorem map_shift_iff {s : ℝ} : Map f (shift a s) (shift b s) ↔ Map f a b :=
  ⟨fun h => by simpa using h.shift (-s), fun h => h.shift s⟩

theorem Map.geo (hf : Map f a b) (hf' : Map f a' b') (t : I) :
    Map f (geo a a' t) (geo b b' t) :=
  map_of_nonpos hf.quasi
    (by simpa [hf.vanishes, hf'.vanishes] using defect_geo hf.quasi a a' b b' t)

theorem map_anchor (hf : B.QuasiAdditive f) (t : ℝ) :
    Map f (anchor B X t) (anchor B Y t) := by
  refine ⟨hf, ?_⟩
  rw [← (StateFamily.represents_anchor B X t).defect_eq (StateFamily.represents_anchor B Y t) hf]
  exact StateFamily.defect_eq_zero_of_caps f (StateFamily.caps_anchor B X le_rfl le_rfl).lower
    (StateFamily.caps_anchor B Y le_rfl le_rfl).upper

theorem map_of_bounds (hf : B.QuasiAdditive f) {t : ℝ} (ha : anchor B X t ≤ a)
    (hb : b ≤ anchor B Y t) :
    Map f a b :=
  (map_anchor hf t).weaken ha hb

end LimitState
