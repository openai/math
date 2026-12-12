module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Arithmetic
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Coercivity

/-!
# Arithmetic interpolation: reduction to sampling

Our sampling statement asks to realize a **finite** collection of generalized
Steinberg tests (with coefficients and archimedean targets) over a common
system of labels. Granting this, we prove interpolation by combining

* the arithmetic coefficient grid,
* masked coercivity,
* Zariski density of the log/output graph.

There is no quantitative hypothesis on the continuous outputs: we only use
finitely many targets and a sufficiently good (but fixed) approximation.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open NumberField Filter Topology
open scoped ComplexConjugate Matrix

variable {F : Type} [Field F]

/-- An embedding notation for integers. -/
def im : 𝓞 F →+* Arch F := realize.comp (algebraMap (𝓞 F) F)

theorem im_ne {x : 𝓞 F} (h : x ≠ 0) (w : InfinitePlace F) : im x w ≠ 0 :=
  (map_ne_zero w.embedding).mpr (show (x : F) ≠ 0 by simpa)

abbrev Axis (F : Type) [Field F] := Bool × Bool × InfinitePlace F
abbrev Position (F : Type) [Field F] := Axis F → ℝ

def pack (x : Bool → Arch F) : Position F
  | (b,false,w) => (x b w).re
  | (b,true,w) => (x b w).im

def unpack (s : Position F) (b : Bool) : Arch F :=
  fun w => ⟨s (b,false,w), s (b,true,w)⟩

@[simp] theorem unpack_pack (x : Bool → Arch F) :
    unpack (pack x) = x := rfl

@[simp] theorem pack_unpack (s : Position F) :
    pack (unpack s) = s := by ext ⟨_,_ | _,_⟩ <;> rfl

@[fun_prop]
theorem unpack_continuous : Continuous (unpack (F := F)) := by
  unfold unpack
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

@[fun_prop]
theorem pack_continuous : Continuous (pack (F := F)) := by
  refine continuous_pi ?_
  rintro ⟨b,_|_,w⟩ <;> simp only [pack] <;> fun_prop

def num (b : Bool) : Row := if b then 1 else 0

theorem all_rows {P : Row → Prop} (hn : ∀ b, P (num b)) (hd : P 2) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact hn false
  · exact hn true
  · exact hd

/-- Shape of an archimedean triple up to common scaling. -/
def shape (s : Position F) : Row → Arch F :=
  ![fun w => Complex.exp (unpack s false w),
    fun w => Complex.exp (unpack s true w), 1]

theorem shape_num (s : Position F) (b : Bool) (w) :
    shape s (num b) w = Complex.exp (unpack s b w) := by cases b <;> rfl

@[simp] theorem shape_two (s : Position F) : shape s 2 = 1 := rfl

theorem shape_add (s t : Position F) : shape (s+t) = shape s * shape t := by
  refine funext (all_rows (fun b => funext (fun w => ?_)) (by simp))
  rw [Pi.mul_apply, Pi.mul_apply, shape_num, shape_num, shape_num, ← Complex.exp_add]
  rfl

theorem shape_ne (s : Position F) : ∀ i w, shape s i w ≠ 0 :=
  all_rows (fun b w => by rw [shape_num]; exact Complex.exp_ne_zero _) (fun _ => one_ne_zero)

@[simp] theorem shape_zero : shape (0 : Position F) = 1 := by
  refine funext (all_rows (fun b => funext (fun w => ?_)) rfl)
  rw [shape_num]
  exact Complex.exp_zero

theorem shape_sum {ι : Type*} (t : Finset ι) (s : ι → Position F) :
    shape (∑ i ∈ t, s i) = ∏ i ∈ t, shape (s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, shape_add, ih]

@[fun_prop] theorem shape_continuous : Continuous (shape (F := F)) := by
  refine continuous_pi (all_rows (fun b => continuous_pi (fun w => ?_)) continuous_const)
  simp only [shape_num]; fun_prop

/-! ### Sampling problem -/

/-- Archimedean-scale target for a triple of products. -/
def aim (c : Row → 𝓞 F) (s : Position F) : Row → Arch F :=
  fun i => im (c i) * shape s i

structure Request (F : Type) [Field F] where
  c : Row → 𝓞 F
  admissible : Admissible c
  s : Position F
  balanced : ∑ i, aim c s i = 0

def argArch (v : Row → Arch F) : Arch F := v 0 / - v 2

theorem aim_ne {c : Row → 𝓞 F} (hc : NonzeroRows c) (s : Position F) (i : Row) (w) :
    aim c s i w ≠ 0 :=
  mul_ne_zero (im_ne (hc i) _) (shape_ne _ _ _)

structure Labels (F : Type) [Field F] where
  A : Type
  finite : Finite A
  box : Cube (Axis F) A
  col : A → Row → 𝓞 F
  nz : ∀ a, NonzeroRows (col a)
  scale : ℝ
  pos : 0 < scale

attribute [instance] Labels.finite

namespace Labels

variable (l : Labels F) {n : ℕ}

def triple (c : Row → 𝓞 F) (x : Fin n → l.A) : Row → 𝓞 F :=
  c * ∏ j, l.col (x j)

def normTriple (c : Row → 𝓞 F) (x : Fin n → l.A) : Row → Arch F :=
  (l.scale ^ n)⁻¹ • fun i => im (l.triple c x i)

theorem triple_nz {c : Row → 𝓞 F} (hc : NonzeroRows c) (x : Fin n → l.A) :
    NonzeroRows (l.triple c x) :=
  hc.mul (.prod fun _ _ => l.nz _)

def Meets (c : Row → 𝓞 F) (x : Fin n → l.A) (U : Set (Position F × (Row → Arch F))) :
    Prop :=
  ∑ i, l.triple c x i = 0 ∧
  (∑ j, l.box.posn (x j), l.normTriple c x) ∈ U

end Labels

def Request.point (r : Request F) : Position F × (Row → Arch F) :=
  (r.s, aim r.c r.s)

/-- Problem in the arithmetic of numbers.

* Request a finite family of patterns (admissible coefficients and
  archimedean shapes). Get a pin radius.
* Choose the number m of initial pins and the order d of marginals. Get
  the number n of suffix labels.
* Choose accuracy parameters: a neighborhood for each pattern, and an
  error tolerance for comparing low-order marginals on suffixes.

We must produce a **common** label system over which the tuples meeting
each request cover a pin slice (see `Cube.Covers`).
-/
def Sampling : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {ι : Type} [Finite ι] (r : ι → Request F),
    ∃ R : ℕ, ∀ d m : ℕ, ∃ n : ℕ,
      ∀ ε : ℝ, 0 < ε → ∀ U : ι → Set (Position F × (Row → Arch F)),
        (∀ i, U i ∈ 𝓝 (r i).point) →
          ∃ l : Labels F, ∀ i, l.box.Covers R m n d ε
            {x | l.Meets (r i).c x (U i)}

/-! ### Archimedean requests from log coordinates -/

def offset (c : Row → 𝓞 F) (b : Bool) (w : InfinitePlace F) : ℂ :=
  Complex.log (- im (c 2) w / im (c (num b)) w)

def logTarget (c : Row → 𝓞 F) (z : Arch F) : Position F :=
  pack (fun b w => Complex.log (if b then 1 - z w else z w) + offset c b w)

theorem aim_logTarget {c : Row → 𝓞 F} (hc : NonzeroRows c) (z : Arch F)
    (hz : ∀ w, z w ≠ 0 ∧ z w ≠ 1) :
    (∑ i, aim c (logTarget c z) i) = 0 ∧ argArch (aim c (logTarget c z)) = z := by
  have e (b : Bool) (w : InfinitePlace F) :
      aim c (logTarget c z) (num b) w =
        (if b then 1-z w else z w) * - im (c 2) w := by
    have h : (if b then 1-z w else z w) ≠ 0 := by
      split
      · exact sub_ne_zero.mpr (hz w).2.symm
      · exact (hz w).1
    have h1 := im_ne (hc (num b)) w
    rw [aim, Pi.mul_apply, shape_num, logTarget, unpack_pack, Complex.exp_add,
      Complex.exp_log h, offset,
      Complex.exp_log (div_ne_zero (neg_ne_zero.mpr (im_ne (hc 2) w)) h1)]
    field_simp
  simp only [num] at e
  have e0 := e false
  have e1 := e true
  simp [-mul_neg] at e0 e1
  have e2 : aim c (logTarget c z) 2 = im (c 2) := by simp [aim]
  constructor
  · rw [Fin.sum_univ_three,e2]
    funext w
    simp only [Pi.add_apply, Pi.zero_apply, e0, e1]
    ring
  · rw [argArch,e2]
    funext w
    exact (div_eq_iff (neg_ne_zero.mpr (im_ne (hc 2) w))).mpr (e0 w)

theorem argArch_continuousAt {c : Row → 𝓞 F} (hc : NonzeroRows c) (s : Position F) :
    ContinuousAt argArch (aim c s) := by
  refine continuousAt_pi.mpr fun w =>
    ((continuous_apply w).comp (continuous_apply (0 : Row))).continuousAt.div
      (((continuous_apply w).comp (continuous_apply (2 : Row))).neg.continuousAt)
      (neg_ne_zero.mpr (aim_ne hc _ _ _))

theorem Labels.argArch_normTriple (l : Labels F) {n : ℕ}
    (c : Row → 𝓞 F) (x : Fin n → l.A) :
    argArch (l.normTriple c x) = realize (argument (l.triple c x)) := by
  funext w
  change _ = w.embedding (_ / - _)
  rw [map_div₀,map_neg]
  simp only [argArch, normTriple, Pi.smul_apply, Pi.div_apply, Pi.neg_apply, Complex.real_smul]
  rw [← mul_neg, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (pow_ne_zero n l.pos.ne')))]
  rfl

/-! ### Changing coordinates in the archimedean tests -/

variable {J : Type}

abbrev Params (F : Type) [Field F] (J : Type) := GridIdx F J → ℂ

def tau (u : Params F J) : J → ℂ := fun j => u (.inr j)

theorem deg_tau : DegreeLE 1 (@tau F _ J) := .pi fun _ => .proj _

def inflate (c : Row → 𝓞 F) (s : Position F) (t : J → ℂ) : Params F J
  | .inl (b,h,w) =>
    let a := unpack s b w - offset c b w
    if h then conj a else a
  | .inr j => t j

theorem inflate_continuous (c : Row → 𝓞 F) :
    Continuous (fun x : Position F × (J → ℂ) => inflate c x.1 x.2) := by
  refine continuous_pi ?_
  rintro (⟨b,_|_,w⟩|j)
  · simp [inflate]; fun_prop
  · simp [inflate]; fun_prop
  · exact (continuous_apply j).comp continuous_snd

theorem inflate_logTarget (c : Row → 𝓞 F) (f : Arch F → J → ℂ) (z : Arch F) :
    inflate c (logTarget c z) (f z) = grid f z := by
  funext i
  rcases i with ⟨_,_,_⟩|j <;> simp [inflate,logTarget,grid]

def hor (c : Row → 𝓞 F) (u : Params F J) : Axis F → ℂ
  | (b,false,w) => (offset c b w).re + 2⁻¹ *
      (u (.inl (b,false,w)) + u (.inl (b,true,w)))
  | (b,true,w) => (offset c b w).im + (-(2⁻¹ * Complex.I)) *
      (u (.inl (b,false,w)) - u (.inl (b,true,w)))

theorem deg_hor (c : Row → 𝓞 F) : DegreeLE 1 (@hor F _ J c) := by
  refine .pi ?_
  rintro ⟨b,_|_,w⟩
  all_goals
    have h (g : Bool) : DegreeLE 1 (fun u : Params F J => u (.inl (b,g,w))) := .proj _
  · exact .add (.const _) (.const_smul ((h false).add (h true)) _)
  · exact .add (.const _) (.const_smul ((h false).sub (h true)) _)

theorem hor_inflate (c : Row → 𝓞 F) (s : Position F) (t : J → ℂ) :
    hor c (inflate c s t) = fun i => (s i : ℂ) := by
  funext i
  rcases i with ⟨b,_|_,w⟩ <;> apply Complex.ext <;>
    simp [hor, inflate, unpack] <;> ring

/-! ### Transfer -/

open DegreeLE

theorem ArithmeticInterpolation.assemblyStep (sample : Sampling) :
    ArithmeticInterpolation := by
  intro F _ _ _ J _ V _ _ x hx O hO hnz f hf hai d p hp haff hstone
  rintro ⟨v,t⟩
  -- Use the coefficient grid.
  refine zero_of_translates x hx (p := fun w => p (w,t))
    (hp.pre (.prodMk .id (.const _))) (fun _ => haff _ _) ?_ v
  intro s hs
  -- Pick our finite family of requests.
  let g (z : O) := grid f z.val
  obtain ⟨Z,hZ,hwindow⟩ := determining_set d g hai
  let r (i : s × Z) : Request F := {
    c := i.1.val
    admissible := hs _ i.1.prop
    s := logTarget i.1.val i.2.val.val
    balanced := (aim_logTarget (hs _ i.1.prop).ne _ (hnz _ i.2.val.prop)).1
  }
  obtain ⟨R,hR⟩ := sample r
  let m := Cube.pins (Axis F) d R
  obtain ⟨n,hn⟩ := hR d m
  obtain ⟨ε,hε,tight⟩ := Cube.exists_tight (Axis F) d R n
  -- Only ask for accuracy in a fixed neighborhood.
  let U (i : s × Z) :=
    {y : Position F × (Row → Arch F) |
      argArch y.2 ∈ O ∧
      inflate i.1.val y.1 (f (argArch y.2)) ∈ window d g Z ε (g i.2.val)}
  have hU (i) : U i ∈ 𝓝 (r i).point := by
    rcases i with ⟨c,z⟩
    let L := 𝓝 (r (c,z)).point
    have hc := (hs _ c.prop).ne
    have ht : Tendsto (fun y => argArch y.2) L (𝓝 z.val.val) := by
      rw [← (aim_logTarget hc _ (hnz _ z.val.prop)).2]
      exact (argArch_continuousAt hc _).tendsto.comp continuous_snd.continuousAt
    have hz := hO.mem_nhds z.val.prop
    have hfz := (hf.continuousAt hz).tendsto.comp ht
    have ht' : Tendsto (fun y => inflate c.val y.1 (f (argArch y.2))) L
        (𝓝 (grid f z.val.val)) := by
      rw [← inflate_logTarget c.val]
      exact (inflate_continuous c.val).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.prodMk_nhds hfz)
    exact inter_mem (ht hz) (ht' (hwindow ε hε _))
  obtain ⟨l,hl⟩ := hn ε hε U hU
  -- Any total tuple will now supply a common translate.
  let k (a : l.A) := pair x (l.col a)
  let a₀ : Fin (m+n) → l.A := fun _ => l.box.p0
  refine ⟨∑ j, k (a₀ j), fun c hc => ?_⟩
  let P (y : (V × V) × Params F J) :=
    p (pair x c + y.1, tau y.2)
  have deg : DegreeLE d P :=
    hp.pre (.prodMk (.add (.const _) .fst) (deg_tau.pre .snd))
  refine Cube.label_zero (c := l.box) hZ tight deg k (deg_hor c) ?_
    a₀ (inflate c (∑ j, l.box.posn (a₀ j)) t) (hor_inflate ..)
  -- On meeting tuples we have perturbed vanishing, by the Steinberg pair.
  intro z hz
  refine (hl (⟨c,hc⟩,⟨z,hz⟩)).mono ?_
  rintro a ⟨hinc, harg, hw⟩
  refine ⟨_,hw,hor_inflate ..,?_⟩
  have nz := (hs _ hc).ne
  obtain ⟨u,b,e,eu,ep⟩ := steinberg x (l.triple_nz nz a) hinc
  have ea : argArch (l.normTriple c a) = realize (u : F) := by rw [eu,l.argArch_normTriple]
  have epa : pair x c + ∑ j, k (a j) = pair x (l.triple c a) := by
    rw [Labels.triple, pair_mul x nz (.prod fun _ _ => l.nz _),
      pair_prod x (fun _ _ => l.nz _)]
  change p (pair x c + ∑ j, k (a j), f (argArch (l.normTriple c a))) = 0
  rw [epa, ep, ea]
  exact hstone u b e (ea ▸ harg)

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
