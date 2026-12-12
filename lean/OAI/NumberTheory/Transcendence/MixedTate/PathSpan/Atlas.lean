module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Frame
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix

/-!
# Compatibility of nets; universal depth-one functions

An `Atlas` specifies nets of word frames for all punctured lines, compatible
with forgetting and scaling, and comparing at ordinary endpoints to actual
path holonomies. This yields a universal family of functions `Atlas.fn`
on the twice-punctured line, governing all high-weight critical edges.
We also prove high-weight vanishing for diagonal edges by passing to
`G_m` and comparing dilation and concatenation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series

def scale (c : ℂˣ) (x : Port) : Port := (c * x.1, c * x.2)

structure Atlas (L : ℕ) where
  net {α : Type} [Finite α] [DecidableEq α] (p : α ↪ ℂ) : Net p L
  ordinary {α : Type} [Finite α] [DecidableEq α] (p : α ↪ ℂ) (x y : Port)
    (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
      ((net p).frame x y).rational = ordinaryRat p ⟨_, hy⟩ ⟨_, hx⟩ L
  push {α β : Type} [Finite α] [DecidableEq α] [Finite β] [DecidableEq β]
    (p : α ↪ ℂ) (q : β ↪ ℂ) (ι : α ↪ β) (c : ℂˣ) (e : ∀ a, p a = c * q (ι a))
    (x y : Port) :
      ∀ v ∈ ((net q).frame x y).rational,
      ∃ w ∈ ((net p).frame (scale c x) (scale c y)).rational, ∀ l, w l = v (l.map ι)
  exp {α : Type} [Finite α] (p : α ↪ ℂ) {x y : poleDomain p} (γ : πpath x y) (a : α) :
    Complex.exp (poleHolonomy p .top γ [a]) = ((y : ℂ) - p a) / ((x : ℂ) - p a)

def AtlasExistence : Prop := ∀ L, Nonempty (Atlas L)

variable {α β : Type} [Finite α] [DecidableEq α] [Finite β] [DecidableEq β] {L : ℕ}

@[simp] lemma scale_one (x : Port) : scale 1 x = x := by simp [scale]

namespace Atlas

variable (A : Atlas L)

abbrev rat (p : α ↪ ℂ) (x y : Port) := ((A.net p).frame x y).rational

lemma isPathMatrix (p : α ↪ ℂ) (x y : Port)
    (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
    IsPathMatrix p ⟨_,hy⟩ ⟨_,hx⟩ L ((A.net p).frame x y).mat where
  deg := WFrame.deg _
  span := A.ordinary p x y hx hy

/-- Action on the empty word. -/
abbrev action (p : α ↪ ℂ) (o : Op) (x y : Port) : TWords ℂ α L :=
  (A.net p).D o x y 1


lemma change_rat (p : α ↪ ℂ) (x y x' y' : Port)
    (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p)
    (ex : x.1 = x'.1) (ey : y.1 = y'.1) :
    A.rat p x y = A.rat p x' y' := by
  rw [rat, rat, A.ordinary p x y hx hy,
    A.ordinary p x' y' (ex ▸ hx) (ey ▸ hy)]
  congr

lemma change_self (p : α ↪ ℂ) (o : Op) (x y : Port)
    (hx : x.1 ∈ poleDomain p) (e : x.1 = y.1) : A.action p o x y = 0 := by
  rw [← (A.net p).d_self o x]
  apply Series.ext
  intro l _
  rw [action, Net.D, Net.D,
    WFrame.D_one_map _ _ ((A.net p).frame x x) id (fun _ => 1) rfl]
  · simp
  intro w hw
  exact ⟨w, (A.change_rat p x x x y hx hx rfl e).le hw, by simp⟩

lemma change_left (p : α ↪ ℂ) (o : Op) (x y x' : Port)
    (hx : x.1 ∈ poleDomain p) (e : x.1 = x'.1) :
    A.action p o x y = A.action p o x' y := by
  change (A.net p).D o x y 1 = _
  rw [(A.net p).cocycle o x x' y, ← action, A.change_self p o x x' hx e, zero_add]

lemma change_action (p : α ↪ ℂ) (o : Op) (x y x' y' : Port)
    (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p)
    (ex : x.1 = x'.1) (ey : y.1 = y'.1) :
    A.action p o x y = A.action p o x' y' := by
  rw [A.change_left _ _ _ _ _ hx ex]
  symm
  rw [action, (A.net p).cocycle o x' y y']
  change _ + A.action p o y y' = _
  rw [A.change_self _ _ _ _ hy ey, add_zero]

lemma scale_coeff (p : α ↪ ℂ) (q : β ↪ ℂ) (ι : α ↪ β) (c : ℂˣ)
    (e : ∀ a, p a = c * q (ι a)) (o : Op) (x y : Port) (l) :
    A.action q o x y (l.map ι) = A.action p o (scale c x) (scale c y) l := by
  symm
  rw [action, Net.D, WFrame.D_one_map _ _ ((A.net q).frame x y)
    ι (fun _ => 1) rfl]
  · rw [Rat.cast_one, one_mul]
  simpa only [Rat.cast_one, one_mul] using A.push p q ι c e x y

end Atlas

def puncture (z : ℂ) : Unit ↪ ℂ := ⟨fun _ => z, fun _ _ _ => rfl⟩

@[simp] lemma puncture_apply (z : ℂ) (a) : puncture z a = z := rfl

@[simp] lemma pole_singleton {x z : ℂ} : x ∈ poleDomain (puncture z) ↔ x ≠ z := by
  simp [mem_poleDomain]

namespace Atlas
variable (A : Atlas L)

lemma pure (p : α ↪ ℂ) (o : Op) (x y : Port) (a : α) (m : ℕ) :
    A.action p o x y (List.replicate m a) =
      A.action (puncture (p a)) o x y (List.replicate m ()) := by
  let ι : Unit ↪ α := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have h := A.scale_coeff (puncture (p a)) p ι 1
    (fun _ => (one_mul _).symm) o x y (List.replicate m ())
  rwa [List.map_replicate, show ι () = a from rfl, scale_one, scale_one] at h

omit [Finite α] [DecidableEq α] in
lemma pole_finite (p : α ↪ ℂ) {x y : poleDomain p} (γ : πpath x y)
    {l : List α} (h : l.length ≤ L) :
    poleHolonomy p (.fin L) γ l = poleHolonomy p .top γ l :=
  by rw [poleHolonomy, poleHolonomy, holonomy_apply, holonomy_apply]; trivial; exact h

lemma low (p : α ↪ ℂ) (φ : ℂ →ₗ[ℚ] ℂ) (hφ : φ tatePeriod = 0) (hL : 1 ≤ L)
    (x y : Port) (a : α) (hx : x.1 ≠ p a) (hy : y.1 ≠ p a) :
    ∃ t, Complex.exp t = (x.1 - p a) / (y.1 - p a) ∧
      A.action p (.low φ hφ) x y [a] = φ t := by
  rw [← List.replicate_one, A.pure, List.replicate_one]
  let q := puncture (p a)
  let u : poleDomain q := ⟨y.1, pole_singleton.mpr hy⟩
  let v : poleDomain q := ⟨x.1, pole_singleton.mpr hx⟩
  let γ : πpath u v := ⟦PathConnectedSpace.somePath _ _⟧
  refine ⟨_, A.exp q γ (), ?_⟩
  rw [← pole_finite _ _ (show [()].length ≤ L from hL)]
  refine WFrame.D_low_one _ _ _ _ ?_ (holonomy_nil ..) ()
  rw [A.ordinary _ _ _ v.property u.property]
  exact poleHolonomy_mem q L γ

omit [DecidableEq α] in
lemma hol_double (p : α ↪ ℂ) {x y : poleDomain p} (γ : πpath x y)
    (L : ℕ) (a : α) (n : ℕ) :
    let v := poleHolonomy p (.fin L) γ
    (v * v : TWords ℂ α L) (List.replicate n a) =
      2 ^ n * v (List.replicate n a) := by
  intro v
  rcases le_or_gt n L with h | h
  case inr =>
    have he : L < (List.replicate n a).length := by simpa
    rw [apply_of_length_gt _ he, apply_of_length_gt _ he, mul_zero]
  have he : (Bound.fin L).Allows (List.replicate n a).length := by simpa
  have sh : IsShuffle (poleHolonomy p .top γ) := holonomy_shuffle _ _
  rw [Series.mul_apply _ _ he, sum_splits, List.length_replicate]
  have t : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  dsimp only [v]
  rw [List.take_replicate, List.drop_replicate, min_eq_left hi,
    pole_finite, pole_finite, pole_finite,
    ← sh.shuffle, shuffleSum_replicate, Nat.add_sub_of_le hi, nsmul_eq_mul]
  all_goals rw [List.length_replicate]; omega

lemma scale_rat {x y : Port} (c : ℂˣ) (hx : x.1 ≠ 0) (e : (scale c y).1 = x.1) :
    A.rat (puncture 0) x y ≤ A.rat (puncture 0) (scale c x) x := by
  rw [← A.change_rat _ (scale c x) (scale c y) (scale c x) x
    (pole_singleton.mpr (mul_ne_zero c.ne_zero hx))
    (pole_singleton.mpr (e.trans_ne hx)) rfl e]
  intro v hv
  obtain ⟨w,hw,h⟩ := A.push (puncture 0) (puncture 0) (.refl _) c (by simp) x y v hv
  have : v = w := text_ext fun i => by rw [h, show ⇑(Function.Embedding.refl Unit) = id from rfl, List.map_id]
  exact this.symm ▸ hw

lemma double_rat {x y z : Port} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0)
    (h : A.rat (puncture 0) x y ≤ A.rat (puncture 0) z x) :
    ∀ v ∈ A.rat (puncture 0) x y, ∃ w ∈ A.rat (puncture 0) z y,
      ∀ l, w l = 2 ^ l.length * v l := by
  rw [rat, A.ordinary (puncture 0) x y (pole_singleton.mpr hx) (pole_singleton.mpr hy),
    ordinaryRat]
  intro v hv
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ hw hu =>
    obtain ⟨w,hw,he⟩ := hw
    obtain ⟨u,hu,hf⟩ := hu
    exact ⟨w + u, Submodule.add_mem _ hw hu, by simp [he,hf,mul_add]⟩
  | smul c _ _ hw =>
    obtain ⟨w,hw,he⟩ := hw
    exact ⟨c • w, Submodule.smul_mem _ _ hw, by simp [he]⟩
  | mem v hv =>
    have q : v ∈ A.rat (puncture 0) x y := by
      rw [rat, A.ordinary _ _ _ (pole_singleton.mpr hx) (pole_singleton.mpr hy)]
      exact Submodule.subset_span hv
    refine ⟨v*v, (A.net _).mul _ _ _ _ (h q) _ q, ?_⟩
    obtain ⟨γ,rfl⟩ := hv
    intro l
    have he : l = List.replicate l.length () := List.eq_replicate_iff.mpr
      ⟨rfl, fun _ _ => rfl⟩
    rw [he, List.length_replicate]
    exact hol_double _ _ _ _ _

lemma pure_vanish (p : α ↪ ℂ) (o : Op) (x y : Port) (a : α)
    (ha : p a = 0) (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) (m : ℕ) (hm : 2 ≤ m) :
    A.action p o x y (List.replicate m a) = 0 := by
  rw [A.pure, ha]
  let g := A.net (puncture 0)
  let c := Units.mk0 (x.1 / y.1) (div_ne_zero hx hy)
  let z := scale c x
  let l := List.replicate m ()
  have incle := A.scale_rat (y := y) c hx (div_mul_cancel₀ _ hy)
  have h1 : g.D o z x 1 l = g.D o x y 1 l := by
    rw [Net.D, WFrame.D_one_map _ _ (g.frame x y) id (fun _ => 1) rfl]
    · simp
    intro v hv
    exact ⟨v, incle hv, by simp⟩
  have h2 : g.D o z y 1 l = 2 ^ m * g.D o x y 1 l := by
    rw [Net.D, WFrame.D_one_map _ _ (g.frame x y) id (fun n => 2 ^ n) (pow_zero _)]
    · simp [l]
    simpa using A.double_rat hx hy incle
  rw [g.cocycle o z x y, Series.add_apply, h1, ← two_mul] at h2
  by_contra hn
  have e := mul_right_cancel₀ (show g.D o x y 1 l ≠ 0 from hn) h2
  have ne : (2:ℕ) < 2 ^ m := by
    simpa using (pow_lt_pow_right₀ (show (1:ℕ) < 2 from by decide)
      (show 1 < m from hm))
  exact ne.ne (by exact_mod_cast e)

end Atlas

def standard : Bool ↪ ℂ :=
  ⟨fun b => if b then 1 else 0, by rintro (_|_) (_|_) <;> simp⟩

@[simp] lemma std_zero : standard false = 0 := rfl
@[simp] lemma std_one : standard true = 1 := rfl

lemma domain_std (z : ℂ) : z ∈ poleDomain standard ↔ z ≠ 0 ∧ z ≠ 1 := by
  simp [mem_poleDomain]

def tailWord (k : ℕ) := true :: List.replicate (k+1) false

@[simp] lemma tail_length (k) : (tailWord k).length = k+2 := by simp [tailWord]

namespace Atlas
variable (A : Atlas L)

/-- Critical coefficient in standard coordinates; to be evaluated away from 0 and 1. -/
def fn (k : ℕ) (z : ℂ) : ℂ :=
  A.action standard (.high k) (port z) (port 0) (tailWord k)

lemma cross (p : α ↪ ℂ) (k : ℕ) (hle : k+3 ≤ L) (x : Port)
    (z b : α) (hz : p z = 0) (hb : p b ≠ 0) (hx : x.1 ≠ 0) (hxb : x.1 ≠ p b) :
    A.action p (.high k) x (port (p z)) (b :: List.replicate (k+1) z) =
      A.fn k (x.1 / p b) := by
  have hzb : z ≠ b := fun e => hb (e ▸ hz)
  let ι : Bool ↪ α :=
    ⟨fun i => if i then b else z, by rintro (_|_) (_|_) <;> simp [hzb,hzb.symm]⟩
  let c := Units.mk0 ((p b)⁻¹) (inv_ne_zero hb)
  have hfalse : ι false = z := rfl
  have htrue : ι true = b := rfl
  have std (i) : standard i = c * p (ι i) := by
    cases i <;> simp [hfalse, htrue, c, hz, hb]
  have s : (scale c x).1 = x.1 / p b := (div_eq_inv_mul ..).symm
  have hu : (scale c x).1 ∈ poleDomain standard :=
    (domain_std _).mpr (s.symm ▸ ⟨div_ne_zero hx hb, mt (div_eq_one_iff_eq hb).mp hxb⟩)
  rw [show b :: List.replicate (k+1) z = (tailWord k).map ι by
    simp only [tailWord, List.map_cons, List.map_replicate, hfalse, htrue],
    A.scale_coeff _ _ _ _ std, fn,
    A.change_left _ _ _ _ (port (x.1 / p b)) hu s]
  exact (A.net _).tangent_coeff _ _ _ _ false (by simp [scale,port,hz]) rfl
    true (by decide) _ (by simpa)

end Atlas

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
