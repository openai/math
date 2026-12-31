module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Ratio.Isolate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Dial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Audition

/-!
# Duets: identifying minimal polynomials

Mixed words and a family of a bounded number of shifted slots yield
joint recurrence lifts. Dense first prefix gives isolation of each
coordinate in these recurrences, and then the two-place determinant
argument identifies the polynomials.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Filter NumberField Polynomial ArithmeticGeometry.Langlands.Word Dial

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}
variable {V : Voice S K ι} {U : Voice S L ι} (hv : V.Good) (hu : U.Good)

namespace Voice

open ArithmeticGeometry.Langlands

variable (V) {t : ℕ}

/-- Shifted reply on all coordinates. -/
def reply (g : G) (j : ℕ) : (ι → Word K t) →+ Word K t :=
  (V.wind.reply t g j).comp (cut (active V.v)).toAddMonoidHom

/-- The first `m+1` replies lift to this word sequence of integers. -/
def Lifts (m : ℕ) (g : G) (x : ι → Word K t) (w : ℕ → 𝓞 E) : Prop :=
  ∀ j ≤ m, V.c.red t (w j) = V.reply g j x

variable {V}
include hv

theorem Good.reply (g : G) (j) (x : ι → Word K t) :
    (V.mic t).pj (S.w ^ j * g) ⬝ᵥ x = V.reply g j x := by
  change pad _ _ ⬝ᵥ _ = _
  rw [pad_dot, ← hv.wind_g]
  rfl

theorem Lifts.recurs {m g n w} {x : ι → Word K ((clock V.c).t n)}
    (h : V.Lifts m g x w) (le : V.wind.mu.natDegree ≤ m) :
    Ratio.Rec (clock V.c) n V.wind.mu w := by
  exact Eq.trans (Finset.sum_congr rfl fun j hj ↦
    congrArg (_ * ·) (h j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans le)))
      (hv.shifts.recurrence ..)

end Voice

def Short (m : ℕ) (r : ℝ) (w : ℕ → 𝓞 E) : Prop :=
  ∀ j ≤ m, house (w j : E) ≤ r

variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

def Script.loss (S : Script G E) (m : ℕ) : ℝ := (max S.speed 1)^m

omit [NumberField E] in
theorem Script.speed_le {j m : ℕ} (le : j ≤ m) : S.speed ^ j ≤ S.loss m :=
  (pow_le_pow_left₀ S.speed_pos.le (le_max_left ..) _).trans
    (pow_le_pow_right₀ (le_max_right ..) le)

def Show.Plays.begin (p : Option G) : Family b (Fin (slots+1)) :=
  play.family p Fin.val (fun j ↦ Nat.lt_succ_iff.mp j.isLt)

include hv hu in
theorem Duet.lifts {s} {seed r} (hr : 0 ≤ r) (hc : 0 ≤ cap)
    (ft : t ≤ fine) (fs : s ≤ fine)
    {p} {o : b.O (play.begin p).base} {g} (hg : Q.atOrbit o g)
    {x} (hx : x ∈ ((mixed V U t s).calls Q seed r).feasible
      (Mix.red V.c U.c) (play.begin p) o) :
    ∃ w, Short slots (r * cap * S.loss slots) w ∧
      V.Lifts slots g (Prod.fst ∘ x) w ∧ U.Lifts slots g (Prod.snd ∘ x) w := by
  have h (j : ℕ) (hj : j ≤ slots) :
      InBox (Mix.red V.c U.c) (r * cap * S.speed ^ j)
        ((mixed V U t s).pj (S.w ^ j * g) ⬝ᵥ x) :=
    (mixed_good hv hu ft fs).slot play hr hg hx (⟨j,Nat.lt_succ_iff.mpr hj⟩ : Fin (slots+1))
  choose! w eq bd using h
  refine ⟨w, fun j hj ↦ (bd j hj).trans
    (mul_le_mul_of_nonneg_left (Script.speed_le hj) (mul_nonneg hr hc)),?_,?_⟩
  · intro j hj
    rw [← hv.reply]
    exact congrArg Prod.fst ((eq j hj).trans (zip_dot ..))
  · intro j hj
    rw [← hu.reply]
    exact congrArg Prod.snd ((eq j hj).trans (zip_dot ..))

include hv hu

variable [Nonempty ι] {perm : Permit}

private theorem oriented (live : S.Live perm) (ext : MixExtraction perm)
    (ne : ∃ x, ‖V.c.emb x‖ ≠ ‖U.c.emb x‖)
    (le : U.wind.mu.natDegree ≤ V.wind.mu.natDegree) :
    ∃ f : E[X], f.map V.c.emb = V.wind.mu ∧ f.map U.c.emb = U.wind.mu := by
  let m := V.wind.mu.natDegree
  let T := (clock V.c).t
  let R n := V.c.base ^ T n * slim n * S.loss m
  have tiny : Ratio.Tiny R := by
    simpa [R,T,mul_comm (S.loss _)] using (Dial.tiny V.c).mul (S.loss m)
  apply Ratio.poly_eq (apart _ _ ne) (tiny.mul 2)
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    hv.shifts.coeff hu.shifts.coeff le
  obtain ⟨d,k,-,⟨A⟩⟩ := casting hv hu 0
  obtain ⟨l,dir⟩ := hv.shifts.directions
  obtain ⟨C,hC⟩ := pair V.c U.c
  filter_upwards [live m (k+1) C,
    ext V.c U.c V.v U.v k d C (Fin (m+1)) (1/2) (by norm_num),
    Dial.eventually_ge V.c zero_lt_one k, Dial.eventually_ge U.c zero_lt_one k,
    Dial.beats V.c zero_lt_one l, tiny 2] with n hl extract lt ls beats hr
  obtain ⟨a,b,link,ok,Q,play⟩ := hl
  obtain ⟨ft,fs,-⟩ := hC n
  obtain ⟨o,vis⟩ := extract ft fs ok _
    (A.mix hv hu play lt ls ft fs le_rfl (slim_le n)) (play.begin none)
  obtain ⟨g,hg⟩ := Q.orbit_surj o
  apply Ratio.isolate_of_density hr _ (vis.dense (Nat.sub_le (T n) l) beats.2) (V.reply g)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,bd,hk,hl⟩ := Duet.lifts hv hu play
      (pow_nonneg V.c.base_pos.le _) (slim_pos _).le ft fs hg hx
    exact ⟨w,hk.recurs hv le_rfl,hl.recurs hu le,fun j hj ↦ ⟨bd j hj,hk j hj⟩⟩
  · intro i hi
    obtain ⟨τ,inj,z⟩ := dir (T n) beats.1 g i hi
    refine ⟨fun x ↦ pad _ (τ x), ?_, ?_⟩
    · intro x y eq
      change V.wind.reply _ g i (cut _ (pad _ _)) = V.wind.reply _ g i (cut _ (pad _ _)) at eq
      rw [cut_pad, cut_pad] at eq
      exact inj eq
    · intro j hj hji x
      change V.wind.reply _ g j (cut _ (pad _ _)) = 0
      rw [cut_pad, z j hj hji]

theorem Duet.minpoly (live : S.Live perm) (ext : MixExtraction perm)
    (ne : ∃ x, ‖V.c.emb x‖ ≠ ‖U.c.emb x‖) :
    ∃ f : E[X], f.map V.c.emb = V.wind.mu ∧ f.map U.c.emb = U.wind.mu := by
  rcases le_total U.wind.mu.natDegree V.wind.mu.natDegree with le | le
  · exact oriented hv hu live ext ne le
  · obtain ⟨f,h,h'⟩ := oriented hu hv live ext (ne.imp fun _ ↦ Ne.symm) le
    exact ⟨f,h',h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
