module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClipBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Tests
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Sample

/-!
Reading marked fees by physical incidence at depths in the value group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open ArithmeticGeometry.Langlands

open AG

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {F : FieldOver R.toGround} {C : Scene S F}

lemma measured_dvd {b r : F.ring} (hb : b ≠ 0) (hr : r ≠ 0) :
    r ∣ b ↔ -Real.log ‖r‖ ≤ -Real.log ‖b‖ := by
  rw [neg_le_neg_iff, Real.log_le_log_iff (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hr)]
  change @Dvd.dvd (unitBall F.K) _ _ _ ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitBall.norm_le_one _)
  · intro h
    have ne : (r : unitBall F.K).val ≠ 0 := fun e => hr (Subtype.ext e)
    refine ⟨⟨(b : unitBall F.K).val / (r : unitBall F.K).val, ?_⟩, ?_⟩
    · change ‖_ / _‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr ne)]
      exact h
    · exact Subtype.ext (mul_div_cancel₀ _ ne).symm

lemma measured_dense (F : FieldOver R.toGround) {a b : ℝ}
    (ha : 0 ≤ a) (h : a < b) :
    ∃ r : F.ring, r ≠ 0 ∧ a < -Real.log ‖r‖ ∧ -Real.log ‖r‖ < b := by
  have hp : 0 < Real.log R.p := Real.log_pos (by exact_mod_cast (Fact.out : R.p.Prime).one_lt)
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr h)
  rw [div_lt_iff₀ hp] at h1
  rw [lt_div_iff₀ hp] at h2
  have e : -Real.log ‖F.scale q‖ = q * Real.log R.p := by
    rw [F.norm_scale, log_pRad, neg_mul, neg_neg]
  have hr : ‖F.scale q‖ ≤ 1 := by
    rw [← Real.log_nonpos_iff (norm_nonneg _), ← neg_nonneg, e]
    exact ha.trans h1.le
  refine ⟨(⟨F.scale q,hr⟩ : unitBall F.K), fun e' => F.scale_ne_zero q
    (congrArg (fun x : unitBall F.K => x.val) e'), ?_⟩
  change a < -Real.log ‖F.scale q‖ ∧ -Real.log ‖F.scale q‖ < b
  rwa [e, and_iff_left h2]

variable {X : A.Rig} {x : X.farm.space F.ring} {t : unitBall F.K}
  {l : A.D.Stone} {u : EStamp X.farm.gd}

section

variable (cal : X.M.Calibrated X.r t C) (y : C.Framed)
    (arr : X.M.Arrived X.r t y.pilot l x)
    (p : u.Vertical X.farm.param)

include cal arr

lemma read_generator {b : F.ring}
    (hb : u.ideal.val x = Ideal.span {b}) :
    b ≠ 0 ∧ X.M.read X.r t y.strings l p.imprint = -Real.log ‖b‖ := by
  let s := arr.touch cal.pos
  obtain ⟨nz,e⟩ := value_of_generator p s.A s.hx hb
  refine ⟨nz, ?_⟩
  rw [cal.read_spec y arr, LinearMap.smul_apply, Parameter.Touch.eval, e]
  exact mul_div_cancel₀ _ cal.pos.ne'

lemma read_div {r : F.ring} (hr : r ≠ 0) :
    u.ideal.val x ≤ Ideal.span {r} ↔
      -Real.log ‖r‖ ≤ X.M.read X.r t y.strings l p.imprint := by
  obtain ⟨b,hb⟩ := u.stamp.principal x
  obtain ⟨nz,e⟩ := read_generator cal y arr p hb
  change u.ideal.val x = _ at hb
  rw [hb, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, e, measured_dvd nz hr]

end

variable {Z : Space (WittVector R.p R.k)} {j : S.Panel}

/-- Read criterion at x via depths. -/
structure Through.Aims {Y : Space R.k} {G : GD Y} {s : Parameter G}
    {v : EStamp G} {T : Trait S} (w : Through T j s v Z)
    (I : QIdeal Z) (x : Y F.ring) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bound {r : F.ring} : r ≠ 0 → 0 < -Real.log ‖r‖ → w.Passes I x r → -Real.log ‖r‖ ≤ δ
  through {r : F.ring} : r ≠ 0 → 0 < -Real.log ‖r‖ → -Real.log ‖r‖ < δ → w.Passes I x r

lemma Cut.read {w : Through A.T j X.farm.param u Z} {I : QIdeal Z} {d : EStamp X.farm.gd}
    {n : ℕ} {δ : ℝ} (cut : Cut w I d) (c : Cap X.farm.param u n)
    (p : d.Vertical X.farm.param)
    (cal : X.M.Calibrated X.r t C) (y : C.Framed) (arr : X.M.Arrived X.r t y.pilot l x)
    (aim : w.Aims I x δ) :
    X.M.read X.r t y.strings l p.imprint = δ := by
  have reg : IsLeftRegular (X.farm.param.val x) :=
    fun _ _ => mul_left_cancel₀ (show X.farm.param.val x ≠ 0 from (arr.touch cal.pos).hx)
  let a := X.M.read X.r t y.strings l p.imprint
  have nn : 0 ≤ a := by
    have := read_div cal y arr p (r := 1) one_ne_zero
    simpa [a] using this.mp (by simp)
  have key {r : F.ring} (hr : r ≠ 0) : w.Passes I x r ↔ -Real.log ‖r‖ ≤ a :=
    (cut.passes_iff c reg).trans (read_div cal y arr p hr)
  change a = δ
  apply le_antisymm
  · by_contra! lt
    obtain ⟨r,hr,h1,h2⟩ := measured_dense F aim.nonneg lt
    exact h1.not_ge (aim.bound hr (aim.nonneg.trans_lt h1) ((key hr).mpr h2.le))
  · by_contra! lt
    obtain ⟨r,hr,h1,h2⟩ := measured_dense F nn lt
    exact h1.not_ge ((key hr).mp (aim.through hr (nn.trans_lt h1) h2))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
