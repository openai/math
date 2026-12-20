module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Point
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Patch
public import OAI.NumberTheory.RankCircuits.XL.Silk.Sections

/-!
# Twisted sections

Here are the prospective sections in each degree. We develop the
twist by the divisor-at-infinity using only spans and absolute values.

We have finiteness and large-degree overlap splitting from the Silk
kit. The explicit gluing theorem `joint` gives a convenient way to
solve additive congruences with controlled degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable [FiberAPI]

namespace Page

variable (A : Page q) {t f : X}

lemma overlap_adj (p : BaseParam q t) (hf : f ∈ A.F)
    (h : ∀ w ∈ sky q, w t = 1 → w f ≤ 1) :
    f ∈ adj (A.B t) t⁻¹ := by
  rw [mem_adj_inv p.ne (by silk [A.t_B p,A.boxB t])]
  obtain ⟨_,_,⟨n,rfl⟩,m⟩ := A.clear (roof_le (t := t)) hf
    (fun g => ∃ n : ℕ, g = t ^ n)
    ⟨0,(pow_zero _).symm⟩
    (fun _ _ ⟨i,e⟩ ⟨j,d⟩ => ⟨i+j,by rw [pow_add,e,d]⟩)
    (fun _ w e => ⟨t,A.t_B p,⟨1,(pow_one _).symm⟩,
      lt_of_le_of_ne w.2 (fun a => e.not_ge (h _ w.1 a))⟩)
  exact ⟨n,m⟩

local notation "H" => axis q

lemma overlaps : A.B H ≤ adj (A.B H⁻¹) H := by
  intro f hf
  have := A.overlap_adj (inverse_axis q) (A.B_le _ hf)
    (fun _ w u => (A.mem_B.mp hf).2 _ ⟨w,by mist only [u]⟩)
  simpa only [inv_inv] using this

lemma overlap_exists : ∃ d : ℕ, ∀ k ≥ d,
    adj (A.B H) H⁻¹ ≤ A.B H + ⌜H ^ k⌝ * A.B H⁻¹ :=
  FG.overlap A.boxO (axis_param q).ne (A.smallB (axis_param q)).fg
    (A.smallB (inverse_axis q)).over A.overlaps

/-- Twisting gap guaranteeing overlap splitting. -/
def gap := stopDelta A.overlap_exists.choose

lemma overlap {k} (h : A.gap ≤ k) :
    adj (A.B H) H⁻¹ ≤ A.B H + ⌜H ^ k⌝ * A.B H⁻¹ :=
  A.overlap_exists.choose_spec k (by rwa [gap,stopDelta_eq] at h)

/-- Sections of degree d. -/
def L (A : Page q) (d : ℕ) :=
  stopDelta (A.B H ⊓ (A.B H⁻¹ * ⌜H ^ d⌝))

lemma complete (d : ℕ) : Thick A.z (A.L d) := by
  rw [L,stopDelta_eq]
  exact A.thick.transfer (FG.sections A.boxO A.integers.noeth
    (A.smallB (axis_param q)).fg ((A.smallB (inverse_axis q)).fg.mul_atom _))

end Page

omit [FiberAPI] in
/-- The degree d allowance at a cut. -/
def weight (q) (w : AV X) (d : ℕ) := max 1 (w (axis q)) ^ d

local notation "H" => axis q

omit [FiberAPI] in
lemma weight_one {w : AV X} (h : w H ≤ 1) (d) : weight q w d = 1 := by
  rw [weight,max_eq_left h,one_pow]

lemma weight_inv {w : AV X} (h : w H⁻¹ ≤ 1) (d) : weight q w d = w (H ^ d) := by
  rw [weight,max_eq_right (by mist only [h,(axis_param q).ne]),map_pow]

omit [FiberAPI] in
lemma weight_add (q w d k) : weight q w (d+k) = weight q w d * weight q w k :=
  pow_add ..

omit [FiberAPI] in
lemma weight_mono (q w) {d k : ℕ} (h : d ≤ k) : weight q w d ≤ weight q w k :=
  pow_le_pow_right₀ (le_max_left ..) h

namespace Page

variable (A : Page q) {f : X} {d : ℕ}

lemma axis_power (d : ℕ) : H ^ d ∈ A.F :=
  A.safe.box.pow_mem ((axis_param q).field A) _

lemma mem_L :
    f ∈ A.L d ↔ f ∈ A.F ∧ ∀ w ∈ sky q, w f ≤ weight q w d := by
  rw [L,stopDelta_eq, Span.mem_inf,A.mem_B]
  constructor
  · rintro ⟨⟨ff,b⟩,c⟩
    refine ⟨ff,fun w hw => ?_⟩
    by_cases h : w H ≤ 1
    · rw [weight_one h]
      exact b w ⟨hw,h⟩
    have k : w H⁻¹ ≤ 1 := by mist only [h]
    rw [weight_inv k]
    obtain ⟨g,m,rfl⟩ := mem_mul_atom.mp c
    mist only [(A.mem_B.mp m).2 w ⟨hw,k⟩]
  rintro ⟨ff,h⟩
  refine ⟨⟨ff,fun w b => (h w b.1).trans (weight_one b.2 d).le⟩, ?_⟩
  have : f / H ^ d ∈ A.B H⁻¹ :=
    A.mem_B.mpr ⟨by silk [A.axis_power d,A.safe],
      fun w b => by mist only [h w b.1,weight_inv b.2 d]⟩
  silk [(axis_param q).ne]

lemma mono_L : Monotone A.L := by
  intro d k h f hf
  obtain ⟨m,b⟩ := A.mem_L.mp hf
  exact A.mem_L.mpr ⟨m,fun w hw => (b w hw).trans (weight_mono _ _ h)⟩

lemma section_of_B (hf : f ∈ A.B H) : ∃ d, f ∈ A.L d := by
  have : f ∈ adj (A.B H⁻¹) H⁻¹⁻¹ := by simpa using A.overlaps hf
  obtain ⟨d,h⟩ := (mem_adj_inv (inverse_axis q).ne
    (by silk [A.t_B (inverse_axis q),A.boxB H⁻¹])).mp this
  refine ⟨d,?_⟩
  rw [L,stopDelta_eq]
  silk [(axis_param q).ne,inv_pow H d]

/-- Gluing with twist. For congruences to target values, as witnessed
at each cut. The hypothesis of local approximability uses all local
rings read by cuts, not just our chosen points. -/
lemma joint {e k} (high : A.gap ≤ k) {D} (sec : D ∈ A.L e) (nz : D ≠ 0)
    (target : AV X → X → Prop)
    (has : ∀ w ∈ sky q, ∃ a, target w a)
    (bound : ∀ w ∈ sky q, ∀ a, target w a → w a ≤ weight q w (e+k))
    (patches : ∀ ⦃R M⦄, A.Reads R M → ∃ f ∈ A.F, ∀ w ∈ beams q R, ∀ a,
      target w a → w (f-a) ≤ w D * weight q w k) :
    ∃ f ∈ A.L (e+k), ∀ w ∈ sky q, ∀ a, target w a → w (f-a) ≤ w D * weight q w k := by
  obtain ⟨df,dw⟩ := A.mem_L.mp sec
  -- On each chart the weight is represented by powers
  -- of a single rational function.
  have chart {t g} (p : BaseParam q t) (gf : g ∈ A.F) (gn : g ≠ 0)
      (gw : ∀ w ∈ roof q t, ∀ d : ℕ, weight q w d = w (g ^ d)) :
      ∃ f ∈ A.F, ∀ w ∈ roof q t, ∀ a, target w a → w (f-a) ≤ w (D*g^k) := by
    refine affine_patch (A.cutsB p) (by silk [A.safe]) (by silk) target
      (A.safe.box.pow_mem gf (e+k)) ?_ ?_
    · exact fun w h a j => (bound w h.1 a j).trans (gw w h _).le
    · intro I h
      obtain ⟨f,hf,j⟩ := patches (reads_loc p h.prime)
      refine ⟨f,hf,fun w i => ?_⟩
      rw [map_mul,← gw w i.1]
      exact j w ⟨i.1.1, ((A.cutsB p).loc h.prime).le_disk i⟩
  obtain ⟨x,xf,xw⟩ := chart (axis_param q) A.safe.box.one_mem one_ne_zero
    (fun _ h _ => by rw [weight_one h.2,one_pow,map_one])
  simp only [one_pow,mul_one] at xw
  obtain ⟨y,yf,yw⟩ := chart (inverse_axis q) ((axis_param q).field A) (axis_param q).ne
    (fun _ h => weight_inv h.2)
  have splitmem : (x-y) / D ∈ A.B H + ⌜H ^ k⌝ * A.B H⁻¹ := by
    refine A.overlap high (A.overlap_adj (axis_param q) (by silk [A.safe]) ?_)
    intro w hw h
    have : Mist.Ultra w := ⟨sky_na hw⟩
    obtain ⟨a,j⟩ := has w hw
    rw [← sub_sub_sub_cancel_right x y a]
    mist only [h,xw w ⟨hw,h.le⟩ a j,yw w ⟨hw,by mist only [h]⟩ a j]
  obtain ⟨u,m,c,hc,eq⟩ := Span.mem_add.mp splitmem
  obtain ⟨z,hz,rfl⟩ := mem_atom_mul.mp hc
  have glue : x - u*D = y + z * (D * H ^ k) := by
    rw [eq_div_iff nz] at eq
    linear_combination -eq
  have good (w) (hw : w ∈ sky q) (a) (j : target w a) :
      w (x - u*D - a) ≤ w D * weight q w k := by
    have : Mist.Ultra w := ⟨sky_na hw⟩
    by_cases h : w H ≤ 1
    · rw [sub_right_comm,weight_one h]
      mist only [xw w ⟨hw,h⟩ a j,(A.mem_B.mp m).2 w ⟨hw,h⟩]
    · have i : w ∈ roof q H⁻¹ := ⟨hw,by mist only [h]⟩
      rw [glue,add_sub_right_comm,weight_inv i.2]
      mist only [yw w i a j,(A.mem_B.mp hz).2 w i]
  refine ⟨_, A.mem_L.mpr ⟨by silk [A.safe,A.B_le H],fun w hw => ?_⟩,good⟩
  have : Mist.Ultra w := ⟨sky_na hw⟩
  obtain ⟨a,j⟩ := has w hw
  mist only [good w hw a j,bound w hw a j,dw w hw,weight_add q w e k,nz]

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
