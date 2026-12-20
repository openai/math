module

public import OAI.NumberTheory.ShaAV.Projectivize.Chart
public import OAI.NumberTheory.ShaAV.Projectivize.FracAt
import Mathlib.Tactic.Abel

/-!
# Regular functions on a charted group
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- Filter of dense opens. -/
def generic : Filter G where
  sets := {s | (interior s).Nonempty}
  univ_sets := by simp
  sets_of_superset h hs := Set.Nonempty.mono (interior_mono hs) h
  inter_sets {s t} hs ht := by
    haveI := B.irred
    change (interior (s ∩ t)).Nonempty
    rw [interior_inter]
    exact nonempty_preirreducible_inter isOpen_interior isOpen_interior hs ht

instance : B.generic.NeBot :=
  Filter.neBot_iff.mpr fun h => by
    have : (interior (∅ : Set G)).Nonempty := empty_mem_iff_bot.mpr h
    simp at this

lemma generic_le (x : G) : B.generic ≤ 𝓝 x :=
  fun _ h => ⟨x, mem_interior_iff_mem_nhds.mpr h⟩

lemma gen {x : G} {p : G → Prop} (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ y in B.generic, p y :=
  B.generic_le x h

lemma tendsto_generic {f : G → G} (hf : Continuous f) (hs : Function.Surjective f) :
    Tendsto f B.generic B.generic := by
  rintro s ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  exact B.generic_le x (hf.continuousAt (mem_interior_iff_mem_nhds.mp hy))

include B in
lemma continuous_translate (a : G) : Continuous (· + a) := by
  apply ((B.continuous_sub_left a).comp (B.continuous_sub_left 0)).congr
  intro x
  change a - (0 - x) = _
  abel

lemma tendsto_translate (a : G) : Tendsto (· + a) B.generic B.generic :=
  B.tendsto_generic (B.continuous_translate a) (fun y => ⟨y-a, sub_add_cancel ..⟩)

lemma tendsto_leftSub (a : G) : Tendsto (a - ·) B.generic B.generic :=
  B.tendsto_generic (B.continuous_sub_left a) (fun y => ⟨a-y, sub_sub_cancel ..⟩)

lemma generic_U : ∀ᶠ y in B.generic, y ∈ B.U := by
  obtain ⟨x, hx⟩ := B.nonempty
  exact B.gen (B.isOpen.mem_nhds hx)

lemma move (x : G) : ∃ a, x + a ∈ B.U := by
  obtain ⟨y, hy⟩ := B.nonempty
  exact ⟨-x + y, by simpa⟩

/-- Regularity at `x`: locally presentable as a rational function
in the coordinates, for any translate of the chart containing the point. -/
def Reg (x : G) (f : G → ℂ) : Prop :=
  ∀ a, x + a ∈ B.U → FracAt (poly fun y => B.c (y + a)) x (𝓝 x) f

variable {B} {x : G} {f g : G → ℂ}

lemma Reg.congr (hf : B.Reg x f) (he : f =ᶠ[𝓝 x] g) : B.Reg x g :=
  fun a ha => (hf a ha).congr he

lemma Reg.const (c : ℂ) : B.Reg x (fun _ => c) := fun _ _ => FracAt.const c

lemma Reg.zero : B.Reg x 0 := .const 0

lemma Reg.one : B.Reg x 1 := .const 1

lemma Reg.add (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y + g y) :=
  fun a ha => (hf a ha).add (hg a ha)

lemma Reg.mul (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y * g y) :=
  fun a ha => (hf a ha).mul (hg a ha)

lemma Reg.neg (hf : B.Reg x f) : B.Reg x (fun y => -f y) := by
  simpa only [neg_one_mul] using (Reg.const (-1)).mul hf

lemma Reg.sub (hf : B.Reg x f) (hg : B.Reg x g) : B.Reg x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Reg.eval {J : Type*} {d : G → J → ℂ}
    (h : ∀ j, B.Reg x (fun y => d y j)) (p : MvPolynomial J ℂ) :
    B.Reg x (fun y => MvPolynomial.eval (d y) p) :=
  fun a ha => FracAt.evals (fun j => h j a ha) p

lemma Reg.cancel (hf : B.Reg x f) (h : f x ≠ 0) (hfg : B.Reg x (fun y => f y * g y)) :
    B.Reg x g :=
  fun a ha => FracAt.cancel (pure_le_nhds x) (hf a ha) h (hfg a ha)

variable (B)

lemma poly_eventually {a : G} (ha : x + a ∈ B.U) {p : MvPolynomial B.ι ℂ}
    (hp : eval (B.c (x + a)) p ≠ 0) :
    ∀ᶠ y in 𝓝 x, y + a ∈ B.U ∧ eval (B.c (y + a)) p ≠ 0 :=
  (B.continuous_translate a).continuousAt ((B.open_poly p).mem_nhds ⟨ha, hp⟩)

variable {B}

lemma Reg.eventually_ne (hf : B.Reg x f) (hn : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨p, q, hq, e⟩ := hf a ha
  simp only [poly_apply] at hq e
  have hp := e.self_of_nhds ▸ mul_ne_zero hq hn
  filter_upwards [B.poly_eventually ha hp, e] with y hp e
  exact right_ne_zero_of_mul (e.symm ▸ hp.2)

lemma Reg.eq (hf : B.Reg x f) (hg : B.Reg x g) (e : f =ᶠ[B.generic] g) : f x = g x := by
  by_contra h
  obtain ⟨y, hy, hn⟩ := (e.and (B.gen ((hf.sub hg).eventually_ne (sub_ne_zero.mpr h)))).exists
  exact hn (sub_eq_zero.mpr hy)

lemma Reg.inv (hf : B.Reg x f) (hn : f x ≠ 0) : B.Reg x (fun y => (f y)⁻¹) := by
  apply hf.cancel hn
  apply Reg.one.congr
  filter_upwards [hf.eventually_ne hn] with y hy
  exact (mul_inv_cancel₀ hy).symm

lemma Reg.div (hf : B.Reg x f) (hg : B.Reg x g) (hn : g x ≠ 0) :
    B.Reg x (fun y => f y / g y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

lemma Reg.translate (a : G) (hf : B.Reg (x + a) f) : B.Reg x (fun y => f (y + a)) := by
  intro b hb
  have e (y : G) : y + a + (b - a) = y + b := by abel
  obtain ⟨p, q, hq, h⟩ := hf (b - a) (by rwa [e])
  simp only [poly_apply, e] at hq
  refine ⟨p, q, hq, ?_⟩
  filter_upwards [(B.continuous_translate a).continuousAt.eventually h] with y h
  simpa only [poly_apply, e] using h

variable (B)

/-- Subtraction preserves fraction-presentability of coordinates, provided
all coordinates in question are valid near the point. -/
lemma sub_frac {S J : Type*} {s : S} {l : Filter S} (hs : pure s ≤ l)
    {c : S → J → ℂ} {u v w : S → G} (hu : ∀ᶠ t in l, u t ∈ B.U)
    (hv : ∀ᶠ t in l, v t ∈ B.U) (hw : ∀ᶠ t in l, w t ∈ B.U)
    (a : G) (he : ∀ t, w t = u t - v t + a)
    (fu : ∀ i, FracAt (poly c) s l (fun t => B.c (u t) i))
    (fv : ∀ i, FracAt (poly c) s l (fun t => B.c (v t) i)) (i : B.ι) :
    FracAt (poly c) s l (fun t => B.c (w t) i) := by
  obtain ⟨p, q, hq, h⟩ := B.sub_local (u s) (v s) a (hs hu) (hs hv)
    (by rw [← he]; exact hs hw) i
  let d (t : S) := Sum.elim (B.c (u t)) (B.c (v t))
  have fd (j) : FracAt (poly c) s l (fun t => d t j) := by
    cases j with
    | inl j => exact fu j
    | inr j => exact fv j
  -- Multiply the local identity by q so it holds also where q = 0.
  apply FracAt.cancel hs (FracAt.evals fd q) hq
  apply FracAt.cancel hs (FracAt.evals fd q) hq
  apply ((FracAt.evals fd q).mul (FracAt.evals fd p)).congr
  filter_upwards [hu, hv, hw] with t hu hv hw
  simp only [Pi.mul_apply]
  by_cases hz : eval (d t) q = 0
  · simp [hz]
  rw [he] at hw ⊢
  exact congrArg _ (h _ hu _ hv hw hz).symm

lemma reg_c (hx : x ∈ B.U) (i : B.ι) : B.Reg x (fun y => B.c y i) := by
  intro a ha
  exact B.sub_frac (u := (· + a)) (v := fun _ => x) (w := id) (pure_le_nhds x)
    ((B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha))
    (.of_forall fun _ => hx) (B.isOpen.mem_nhds hx) (x - a)
    (by intro y; dsimp; abel) FracAt.var (fun _ => FracAt.const _) i

lemma reg_translate {a : G} (ha : x + a ∈ B.U) (i : B.ι) :
    B.Reg x (fun y => B.c (y + a) i) :=
  (B.reg_c ha i).translate a

lemma reg_leftSub {a : G} (ha : a - x ∈ B.U) (i : B.ι) :
    B.Reg x (fun y => B.c (a - y) i) := by
  intro b hb
  exact B.sub_frac (u := fun _ => a - x) (v := (· + b)) (w := (a - ·)) (pure_le_nhds x)
    (.of_forall fun _ => ha) ((B.continuous_translate b).continuousAt (B.isOpen.mem_nhds hb))
    ((B.continuous_sub_left a).continuousAt (B.isOpen.mem_nhds ha)) (x + b)
    (by intro y; abel) (fun _ => FracAt.const _) FracAt.var i

lemma reg_of_frac {a : G} (ha : x + a ∈ B.U)
    (hf : FracAt (poly fun y => B.c (y + a)) x (𝓝 x) f) : B.Reg x f := by
  obtain ⟨p, q, hq, e⟩ := hf
  apply (Reg.eval (B.reg_translate ha) q).cancel hq
  exact (Reg.eval (B.reg_translate ha) p).congr (e.mono fun _ h => h.symm)

variable {B}

lemma Reg.eventually (hf : B.Reg x f) : ∀ᶠ y in 𝓝 x, B.Reg y f := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨p, q, hq, e⟩ := hf a ha
  rw [poly_apply] at hq
  filter_upwards [B.poly_eventually ha hq, eventually_eventually_nhds.mpr e] with y h e
  exact B.reg_of_frac h.1 ⟨p, q, h.2, e⟩

lemma Reg.frac (hf : B.Reg x f) (hx : x ∈ B.U) : FracAt (poly B.c) x (𝓝 x) f := by
  simpa only [add_zero] using hf 0 (by rwa [add_zero])

end SAV.Projectivize.Chart
