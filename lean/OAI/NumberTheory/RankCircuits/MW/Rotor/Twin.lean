/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Koszul
public import OAI.NumberTheory.RankCircuits.EC.Escort

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

section Construction
open EC Tariff

variable {E : Env}

@[internal] def cruise (E : Env) (z : Ink) (n : ℕˢ) := tint E z / 2 / (n:ℝˢ)^2

@[internal] def Twin (z : Ink) (n : ℕˢ) (a b : Card E) :=
  Ratio (2*n^2) z a ∧ Ratio (2*n^2) z b ∧ Ratio (2*n^2) 0 (b/a) ∧
    ∀ i,
      let D := post E (cruise E z n)
      D.Cost (a i) ∧ D.Cost (b i) ∧
      (D-(post E 0+post E 0)).Covers (a i) (b i)


def rawTwin (j : Job E) (z : Z) (n : ℕ)
    (q : (Grid j.d → j.K) × (Grid j.d → j.K)) :=
  j.Ratio ((2*n^2:ℕ):ℤ) z q.1 ∧ j.Ratio ((2*n^2:ℕ):ℤ) z q.2 ∧
    j.Ratio ((2*n^2:ℕ):ℤ) 0 (q.2/q.1) ∧
    ∀ i,
      let D := j.postage (E.height (pr z)/2/(n:ℝ)^2)
      D.Cost (q.1 i) ∧ D.Cost (q.2 i) ∧
      D-(j.postage 0+j.postage 0) ≤ Divisor.prin (q.1 i) ⊔ Divisor.prin (q.2 i)

@[internal] def tandem (E : Env) (z : Ink) (n : ℕˢ) : Card E ×ᵢ Card E :=
  ★[j := Igneous.job E](Classical.epsilon (rawTwin j z n))

@[internal] def lead (E : Env) (z : Ink) (n : ℕˢ) : Card E := ★[q := tandem E z n](q.1)
@[internal] def tail (E : Env) (z : Ink) (n : ℕˢ) : Card E := ★[q := tandem E z n](q.2)

theorem twin {z : Ink} {n : ℕˢ} (paint : Paint E z) (d : n ∣ Igneous.masterN E) :
    Twin z n (lead E z n) (tail E z n) := by
  standardize with paint d
  let j := capture
  change rawTwin j z n (Classical.epsilon (rawTwin j z n))
  apply Classical.epsilon_spec

  have p := Nat.pos_of_dvd_of_pos d (NeZero.pos _)
  let : NeZero n := ⟨p.ne'⟩
  let w := Z.frac n z
  have lab : n • w = z := Z.nsmul_frac ..
  have level : pr w ∈ E.level (16*j.d^3) := by
    have dv : j.paintN*n ∣ 16*j.d^3 := by
      rw [show 16*j.d^3 = (j.paintN*j.d)*2 by unfold Job.paintN; ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ d) _
    exact E.level_mono dv (E.frac_level paint)
  obtain ⟨a,b,ra,rb,r,h⟩ := j.escort' w level
  refine ⟨⟨fun i => a (n • i), fun i => b (n • i)⟩, ?_, ?_, ?_, ?_⟩
  · simpa [lab,mul_comm] using ra.pull_nat n
  · simpa [lab,mul_comm] using rb.pull_nat n
  · simpa [mul_comm, Pi.div_def] using r.pull_nat n
  intro i
  have ht : E.height (pr z)/2/(n:ℝ)^2 = E.height (pr w)/2 := by
    rw [← lab,map_nsmul,E.height_nsmul]; field_simp
  rw [ht]
  obtain ⟨ha,hb,g⟩ := h (n • i)
  refine ⟨ha.cost,hb.cost,?_⟩
  have neg (x : ℝ) : j.postage x - (j.postage 0+j.postage 0) = -j.postage (-x) := by
    simp [Job.postage]; abel
  dsimp only; rw [neg]
  intro v
  rcases le_max_iff.mp (g v) with l|l
  · exact le_sup_of_le_left ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l)).mpr l)
  · exact le_sup_of_le_right ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l)).mpr l)

end Construction

variable {R}

open Stage Tariff

theorem modestPost {t : ℝˢ} (m : S.r.Mod (t / S.N)) :
    S.Modest (post C.E t) := by
  rw [post_eq]; exact (Modest.arch m).add (spare_post _).modest

theorem feePost {t : ℝˢ} (m : S.r.Mod (t / S.N)) :
    S.fee (post C.E t) =ₐ[S.D.r] C.G.res (t / S.N) := by
  rw [(modestPost m).fee_eq,post_eq,amount_add,amount_arch]
  rtrop only [m,(spare_post S).2]

variable (R)

/-- Price denominator, n squared. -/
def spin (_ : Rotor C S) (n : ℕˢ) : C.G.R := C.G.res ((n:ℝˢ)^2)

/-- Long escort witnesses. -/
structure Flight (x : C.Loop) (z : Ink) (n : ℕˢ) (a b : Card C.E) (t : ℝˢ) : Prop where
  mark : R.Mark z
  n_good : 0 < n ∧ S.r.Mod n
  paid : 0 ≤ t ∧ S.r.Mod (t / S.N)
  fare : S.fee (post C.E t) =ₐ[S.D.r] R.p * R.charge z / R.spin n
  ratio : Ratio (2*n^2) z a
  ratio_b : Ratio (2*n^2) z b
  ratio_ba : Ratio (2*n^2) 0 (b/a)
  signed : C.Sign (post C.E t) (C.draw x a)
  signed_b : C.Sign (post C.E t) (C.draw x b)
  pencil : S.base.tag.Pencil (C.play S.s (C.draw x a)).hom (C.play S.s (C.draw x b)).hom
    (S.fee (post C.E t))


variable {R}
theorem draw_at (x : C.Loop) (a : Card C.E) (i) : C.draw x a i = a (x i) := by
  standardize; rfl

theorem Mark.flight {z n} (h : R.Mark z)
    (x : C.Loop) (d : n ∣ Igneous.masterN C.E) (p : 0 < n) (m : S.r.Mod n) :
    R.Flight x z n (lead C.E z n) (tail C.E z n) (cruise C.E z n) := by
  obtain ⟨ra,rb,r,c⟩ := twin h.paint d
  let t := cruise C.E z n
  have pn : 1 ≤ (n:ℝˢ) := by standardize with p; exact_mod_cast p
  have nn : 0 ≤ t := by unfold t cruise; trop
  have paid : S.r.Mod (t/S.N) := by
    unfold t cruise
    rw [div_right_comm _ ((n:ℝˢ)^2),div_right_comm _ 2]
    trop -triggers only [pn,h.mod]
  have sa : C.Sign (post C.E t) (C.draw x (lead C.E z n)) := fun i => by
      simp only [draw_at]; exact (c (x i)).1
  have sb : C.Sign (post C.E t) (C.draw x (tail C.E z n)) := fun i => by
      simp only [draw_at]; exact (c (x i)).2.1
  refine ⟨h,⟨p,m⟩,⟨nn,paid⟩,?_,ra,rb,r,sa,sb,?_⟩
  · refine (feePost paid).trans ?_
    have eq : t / S.N = (1/(2*R.η)) * R.q z / (n:ℝˢ)^2 := by
      unfold t cruise q; field_simp [R.price.1.ne']
    rw [eq,h.eq]
    unfold spin Rotor.p
    have pm : C.G.Mod (1/(2*R.η)) := by trop
    have qm : C.G.Mod (R.q z) := by trop only [h.small,R.below]
    rw [Scale.res_div (pm.mul qm) (by trop) (by trop),Scale.res_mul pm qm]
    trop -triggers only
  exact pencil ⟨post_nn _ nn, modestPost paid⟩ ((spare_post S).add (spare_post S))
    sa sb (ra.bright _) (rb.bright _) (fun i => by
      simp only [draw_at]; exact (c (x i)).2.2)
