module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FDisk
public import OAI.NumberTheory.Transcendence.Exponential.RR.FWordBounds
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Running the connection on a residue disk

The coarse denominator bound (logarithmic cost per integration)
suffices, since ε, thus the radius in the Tate algebra, is fixed.
We obtain (i) the solution applicability certificate, (ii) the
bounds to be used in the shift (next file).
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open PowerSeries Filter
open scoped Topology

variable {k : Type} [Field k] {l : Line k} {a b : Point k l.R}
  {p : ℕ} [Fact p.Prime] {v : k →+* ℂ_[p]}
  {D I α : Type} {ω : α → Ω[l.R⁄k]}
  {M : α → Matrix I I k} {r : ℕ} {ε h : ℝ}

local instance radiusPos (ε : ℝ) : Fact (0 < exp (-ε)) := ⟨Real.exp_pos _⟩

lemma tate_geometric {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {s : PowerSeries K} {b : ℝ} (hε : 0 < ε)
    (h : ∀ n : ℕ, ‖coeff n s‖ ≤ exp (b + n * (ε/2))) :
    ∃ u : Tate K (exp (-ε)), Tate.forget u = s ∧ ‖u‖ ≤ exp b := by
  have hq : exp (-ε/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have le (n : ℕ) : ‖coeff n s‖ * exp (-ε)^n ≤ exp b * exp (-ε/2)^n := by
    apply (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmem : IsRestricted (exp (-ε)) s := by
    apply (PowerSeries.isRestricted_iff' (exp (-ε)) _).mpr
    refine squeeze_zero (fun n => by positivity) le ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (exp b)
  exact ⟨⟨s,hmem⟩, rfl, Tate.norm_le_iff.mpr (fun n => (le n).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq.le)))⟩

lemma tate_uniform {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {s : PowerSeries K} {b : ℝ} (hε : 0 < ε) (h : ∀ n, ‖coeff n s‖ ≤ exp b) :
    ∃ u : Tate K (exp (-ε)), Tate.forget u = s ∧ ‖u‖ ≤ exp b :=
  tate_geometric hε fun n => (h n).trans (by gcongr; apply le_add_of_nonneg_right; positivity)

def Secure (x : k) (ε : ℝ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (v : k →+* ℂ_[p]), ‖v x‖ < 1 → ‖v x‖ ≤ exp (-100*ε)

section
variable [NumberField k]

abbrev atPadic (v : k →+* ℂ_[p]) : Emb k :=
  Emb.ofCompleted (some ⟨p,Fact.out⟩) v

lemma atPadic_abv (x : k) : (atPadic v).abv x = ‖v x‖ := by
  rw [← Emb.norm_cHom, atPadic, Emb.cHom_ofCompleted]

lemma secure (x : k) : ∃ ε, 0 < ε ∧ Secure x ε := by
  by_cases hx : x = 0
  · exact ⟨1, zero_lt_one, fun v _ => by rw [hx, map_zero, norm_zero]; positivity⟩
  have f : {w : Place k | w.abv x < 1}.Finite :=
    (eventually_cofinite.mp (Place.eventually_one hx)).subset fun _ h => ne_of_lt h
  suffices ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ w ∈ {w : Place k | w.abv x < 1}, w.abv x < exp (-100*ε) by
    obtain ⟨ε,h,hε⟩ := (this.and (eventually_mem_nhdsWithin)).exists
    refine ⟨ε,hε, fun v hv => ?_⟩
    rw [← atPadic_abv, ← Emb.place_abv] at hv ⊢
    exact (h _ hv).le
  refine f.eventually_all.mpr (fun w hw => ?_)
  exact ((show ContinuousWithinAt (fun ε : ℝ => exp (-100*ε)) _ 0 by fun_prop)).eventually
    (lt_mem_nhds (by simpa using hw))
end

variable [Fintype α] [Fintype I] [DecidableEq I]

namespace Stops

def center (d : Stops M r) (ω : α → Ω[l.R⁄k]) (b : Point k l.R) (v : k →+* ℂ_[p]) :
    Coord I I (PowerSeries ℂ_[p]) :=
  .of (d.fore (A := Cover.unit l) ω (b.extend v)) (d.back _ _) (d.fore_back _ _) (d.back_fore _ _)

lemma solution (d : Stops M r) :
    FundamentalDisk ω M b v (d.center ω b v).mat :=
  ⟨d.constant_fore .., d.deriv_fore ..⟩

lemma solution_unique (d : Stops M r) {G} (h : FundamentalDisk ω M b v G) :
    G = (d.center ω b v).mat := by
  rw [d.factor (A := Cover.unit l) ω (b.extend v) h.deriv, h.initial]
  simp [center, Coord.of]

end Stops

lemma Carries.unique (d : Stops M r) {T T'} (hT : Carries ω M a b v T)
    (hT' : Carries ω M a b v T') : T = T' := by
  obtain ⟨G,h,u⟩ := hT
  obtain ⟨G',h',u'⟩ := hT'
  rw [d.solution_unique h] at u
  rw [d.solution_unique h'] at u'
  exact Matrix.ext fun i j => (u i j).unique (u' i j)

def Run (d : Stops M r) (ω : α → Ω[l.R⁄k]) (b : Point k l.R) (v : k →+* ℂ_[p])
    (G : Coord I I (Tate ℂ_[p] (exp (-ε)))) : Prop :=
  G.map Tate.forget = d.center ω b v

namespace Run

variable {G : Coord I I (Tate ℂ_[p] (exp (-ε)))} {d : Stops M r}

lemma mat (h : Run d ω b v G) :
    G.mat.map Tate.forget = (d.center ω b v).mat :=
  congrArg Coord.mat h

lemma inv (h : Run d ω b v G) :
    G.inv.map Tate.forget = (d.center ω b v).inv :=
  congrArg Coord.inv h

lemma total (h : Run d ω b v G) {x : ℂ_[p]} (hx : ‖x‖ ≤ exp (-ε)) (i j) :
    HasSum (fun n => coeff n ((d.center ω b v).mat i j) * x^n) ((G.map (Tate.eval hx)).mat i j) := by
  rw [← h.mat]
  exact Tate.hasSum_eval hx _

lemma carries (h : Run d ω b v G) (ha : ‖v (a l.t - b l.t)‖ ≤ exp (-ε)) :
    Carries ω M a b v (G.map (Tate.eval ha)).mat :=
  ⟨_, d.solution, h.total ha⟩

omit [DecidableEq I] in
lemma small_eval {b : ℝ} (hg : G.Small b) {x : ℂ_[p]} (hx : ‖x‖ ≤ exp (-ε)) :
    (G.map (Tate.eval hx)).Small b :=
  ⟨fun i j => (Tate.norm_eval_le hx _).trans (hg.1 i j),
   fun i j => (Tate.norm_eval_le hx _).trans (hg.2 i j)⟩

end Run

private lemma coarse_fits (he : 2/ε ≤ h) (hε : 0 < ε) (hh : 100 ≤ h) (hr : r ≤ h) (n : ℕ) :
    r * log (1+n) + r * h^2 ≤ 2*h^3 + n * (ε/2) := by
  have h1 : 1 ≤ h := by linarith
  have hp : 0 < h := by linarith
  have ht : 1 ≤ ε/2*h := by rw [div_le_iff₀ hε] at he; linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + n : ℝ) / h^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have le : log (1+n) ≤ n/h^2 + h^2 := by
    rw [add_div] at hlog
    linarith [show 1/h^2 ≤ 1 from div_le_self zero_le_one (one_le_pow₀ h1),
      Real.log_le_sub_one_of_pos (show 0 < h^2 by positivity)]
  calc
    _ ≤ h * (n/h^2 + h^2) + h * h^2 := by
      gcongr
      exact Real.log_nonneg (by simp)
    _ = 2*h^3 + n * (1/h) := by field_simp; ring
    _ ≤ _ := by gcongr 2; exact (div_le_iff₀ hp).mpr ht

variable [NumberField k]

namespace Disk

private lemma fore_tate {A : Cover l} (b : A.Pt (.id k)) (ω : α → Ω[A⁄k])
    (forms : ∀ i n, ‖coeff n (A.taylor (b.map v) (A.ω.symm (ω i)))‖ ≤ 1)
    (he : 2/ε ≤ h) (hε : 0 < ε) (hh : 100 ≤ h) (hr : r ≤ h)
    (size : Size M (atPadic v) (h^2) h) (d : Stops M r) (i j) :
    ∃ u : Tate ℂ_[p] (exp (-ε)), Tate.forget u = d.fore ω (b.map v) i j ∧
      ‖u‖ ≤ exp (2*h^3) := by
  apply tate_geometric hε
  intro n
  have bounds : ∀ i n, (atPadic v).abv (coeff n
      (A.taylor b (A.ω.symm (ω i)))) ≤ exp (((n:ℝ)+1)*0) := by
    intro i n
    rw [atPadic_abv, Cover.coeff_taylor, mul_zero, Real.exp_zero]
    have hf := forms i n
    rw [Cover.coeff_taylor] at hf
    exact hf
  rw [← d.map_fore, map_apply, coeff_map, ← atPadic_abv]
  apply (d.fore_bound (ω := ω) (p := b) (v := atPadic v) size bounds (fees_coarse _) n i j).trans
  rw [mul_zero, zero_add, show (atPadic v).arch (2*h) = 0 from rfl, add_zero]
  exact Real.exp_le_exp.mpr (coarse_fits he hε hh hr n)

private lemma lift_coord {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (G : Coord I I (PowerSeries K))
    (mat : ∀ i j, ∃ u : Tate K (exp (-ε)), Tate.forget u = G.mat i j ∧ ‖u‖ ≤ exp h)
    (inv : ∀ i j, ∃ u : Tate K (exp (-ε)), Tate.forget u = G.inv i j ∧ ‖u‖ ≤ exp h) :
    ∃ H : Coord I I (Tate K (exp (-ε))), H.map Tate.forget = G ∧ H.Small h := by
  choose f hf h1 using mat
  choose g hg h2 using inv
  have hm : (of f).map Tate.forget = G.mat := Matrix.ext hf
  have hi : (of g).map Tate.forget = G.inv := Matrix.ext hg
  have he : of f * of g = 1 := Matrix.map_injective Tate.forget_injective (by
    beta_reduce
    rw [Matrix.map_mul, hm, hi, G.mat_inv]
    simp)
  exact ⟨.of _ _ he (mul_eq_one_comm.mp he), Coord.ext hm, h1, h2⟩

variable [Cover.DiskKit]

lemma run (disk : Disk ω a b v)
    (he : 2/ε ≤ h) (hε : 0 < ε) (hh : 100 ≤ h) (hr : r ≤ h)
    (size : Size M (atPadic v) (h^2) h) (d : Stops M r) :
    ∃ G : Coord I I (Tate ℂ_[p] (exp (-ε))), Run d ω b v G ∧ G.Small (2*h^3) :=
  lift_coord _
    (fore_tate (A := Cover.unit l) b ω disk.forms_b he hε hh hr size d)
    (fun i j => fore_tate (A := Cover.unit l) b ω disk.forms_b he hε hh hr
      size.dual_size d.dual_stops j i)

lemma runs_at (disk : Disk ω a b v) (d : Stops M r)
    {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    ∃ ε, ‖x‖ ≤ exp (-ε) ∧ ∃ G, Run (ε := ε) d ω b v G := by
  obtain ⟨y,hxy,hy⟩ := exists_between hx
  have yp : 0 < y := (norm_nonneg x).trans_lt hxy
  let ε := -log y
  refine ⟨ε, by simpa [ε, Real.exp_log yp] using hxy.le, ?_⟩
  have he : 0 < ε := neg_pos.mpr (Real.log_neg yp hy)
  have t : ∀ᶠ h in atTop, Allowed Unit M r h := by
    filter_upwards [eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _]
      with h h₁ h₂ h₃ using ⟨h₁, h₂, h₃, d⟩
  obtain ⟨h,th,hh,hε,hd,ha⟩ := (t.and ((eventually_ge_atTop 100).and
    ((eventually_ge_atTop (2/ε)).and ((eventually_ge_atTop (Module.finrank ℚ k : ℝ)).and
      (eventually_ge_atTop (1 + (Fintype.card α : ℝ))))))).exists
  obtain ⟨G,good,-⟩ := disk.run hε he hh th.depth (th.letterSize hd ha _) d
  exact ⟨G, good⟩

theorem certificate [CurveTopo] [CurveConn] [Algebra k qbar]
    (disk : Disk ω a b v) : DiskCertificate k l a b α ω p v where
  analytic _ h := disk.analytic h
  matching _ h _ := disk.matching h
  solution _ _ _ _ _ d := by
    refine ⟨⟨_,d.solution,fun _ => d.solution_unique⟩, ?_, ?_⟩
    · intro G h x hx i j
      obtain ⟨ε,he,U,u⟩ := disk.runs_at d hx
      rw [d.solution_unique h]
      exact (u.total he i j).summable
    · obtain ⟨ε,he,U,u⟩ := disk.runs_at d disk.close
      exact ⟨_, u.carries he, (U.map (Tate.eval he)).units.isUnit⟩

end Disk

theorem Certificate.assemblyStep [Cover.DiskKit] [CurveTopo] [CurveConn] [FreeCurve] :
    Certificate where
  complex _ _ _ _ _ _ _ _ := complex_certificate
  line _ _ _ _ := ⟨inferInstance, line_geoConn _⟩
  disk _ _ _ _ _ _ _ _ _ _ _ _ _ := Disk.certificate

end OAI.NumberTheory.Transcendence.Exponential.RR.F
