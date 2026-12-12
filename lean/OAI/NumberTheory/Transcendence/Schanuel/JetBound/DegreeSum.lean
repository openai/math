module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
import OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep
import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot

/-!
# A strict degree bound for jet profiles

The upper estimate uses a two-step flag pulled back from the jet space over the
auxiliary field. The lower estimate uses the degree-zero part of the active flag.
Together they give the strict inequality required by `Certificates`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking
open Fintype (card)

/-- Parameters tuned to an active slope floor set before path seed
generation. -/
structure GapParameters (n : ℕ) (floor : ℝ) (d m : ℕ) : Prop where
  d_pos : 0 < d
  le : d ≤ m
  shape : ∃ M, 0 < M ∧ d = degree n M ∧ m = M*d
  margin : 2 * (d : ℝ) * mulGap n < floor * m

lemma exists_gapParameters (n : ℕ) {floor : ℝ} (h : 0 < floor) :
    ∃ d m, GapParameters n floor d m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (mulGap n : ℝ) / floor)
  have h0 : 0 < M := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hM)
  let d := degree n M
  have dp : 0 < d := degree_pos ..
  refine ⟨d,M*d,dp, Nat.le_mul_of_pos_left d h0, ⟨M,h0,rfl,rfl⟩, ?_⟩
  rw [mul_right_comm, Nat.cast_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' h).mp hM) (Nat.cast_pos.mpr dp)

private lemma sum_cut {n d m : ℕ} {floor : ℝ} (h : GapParameters n floor d m)
    {I : Type*} [Fintype I] [Nonempty I] {a : I → ℕ} (w : TopDegreeBound (mulGap n) m a)
    {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f (a i)) (high : floor * m ≤ f m) :
    2 * (d : ℝ) * card I < ∑ i, f (a i) := by
  let s := Finset.univ.filter (fun i => a i = m)
  have sp : 0 < s.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le w.2)
  calc
    _ ≤ 2 * (d : ℝ) * (mulGap n * (s.card : ℝ)) := by
      gcongr
      exact_mod_cast w.2
    _ < f m * s.card := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (h.margin.trans_le high) (by positivity)
    _ = ∑ i ∈ s, f m := by simp [mul_comm]
    _ = ∑ i ∈ s, f (a i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)

section Flat

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Type} {u : Ultrafilter D}
  {k s : LogScale u} {N b d m : ℕ}

/-- Flat profiles, with all weight and dormancy data trivialized. -/
def flat (w e : ℕ) (A : Frame I (UltraGerm u ℂ)) : Profile u I :=
  ⟨fun _ => w, A, ⟨fun _ => e,1⟩⟩

lemma tame_flat {w e : ℕ} {A : Frame I (UltraGerm u ℂ)}
    (hw : w ≤ N) (he : e ≤ N) (ha : ∀ i, A.degree i ≤ N)
    (mat : s.All .mild A.mat) (coor : s.All .mild A.coor) :
    (flat w e A).Tame k s N :=
  ⟨fun _ => hw, ha, fun _ => he, mat, coor,
    LogScale.All.sub_one, LogScale.All.sub_one, ShiftGE.one⟩

def oneRow (u : Ultrafilter D) (b d : ℕ) : Profile u Unit :=
  flat b (b+d) ⟨fun _ => 0,1⟩

lemma tame_oneRow (h : b+d ≤ N) : (oneRow u b d).Tame k s N :=
  tame_flat (by omega) h (fun _ => Nat.zero_le _) LogScale.All.sub_one.toMild LogScale.All.sub_one.toMild

/-- The heart of tuning. Weight/dormancy losses cost at most
2d per column relative to the lower profile. -/
lemma price_flat {n : ℕ} {floor : ℝ} [Nonempty I]
    (tune : GapParameters n floor d m) (hm : m ≤ N) (bd : b+d ≤ N)
    {A : Frame I (UltraGerm u ℂ)} (w : TopDegreeBound (mulGap n) m A.degree)
    {a : ℕ → ℝ} (rate : Rate floor N m a) :
    (flat (b+d) b A).degreeSum a < card I * (oneRow u b d).degreeSum a := by
  have cut := sum_cut tune w
    (fun i => rate.base ▸ rate.mono 0 _ (Nat.zero_le _) ((w.1 i).trans hm)) rate.pay
  have dorm := mul_le_mul_of_nonneg_left
    (rate.mono b _ (by omega) bd) (Nat.cast_nonneg (α:=ℝ) (card I))
  simp [oneRow,flat,Profile.degreeSum,rate.base,Finset.sum_sub_distrib]
  linarith only [cut,dorm]

end Flat

lemma via_wt {I L R : Type*} [Zero R]
    {w : I → ℕ} {w' : L → ℕ} {M : Matrix L I R}
    (h : ∀ i j, w j ≤ w' i) : PreservesWeights w w' M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

lemma via_deg {I L R : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    [CommRing R] {A : Frame I R} {B : Frame L R} {M : Matrix L I R}
    (h : ∀ i j, B.degree i ≤ A.degree j) : A.Arrow B M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

namespace Focus

variable {ι J D : Type} [Fintype ι] [Fintype J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} {P : ApproxData J y z U}
    {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u}

lemma small_momentMap (d : ℕ) (h : t.Fits k s) :
    k.log.All .sub (momentMap d t.p t.W) :=
  momentMap_sub _ (t.p_small h.high) (t.W_small h.high)

lemma see_momentMap (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    t.see (den P ^ d) • affMat d (P.Q.map t.see) 0 := by
  rw [map_momentMap,t.see_W,← see_den,momentMap_eq,map_pow]

lemma as_seen (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    ((den P ^ d) • affMat d P.Q 0).map t.see := by
  rw [Matrix.map_smulₛₗ t.see t.see _ (map_mul t.see _), map_affMat_linear, see_momentMap]

lemma split_momentMap [DecidableEq J] (d : ℕ) (k : LogScale u) :
    ∃ R : Matrix (Mon J d) (Mon (Option ι) d) (UltraGerm u ℂ),
      R * (momentMap d t.p t.W).map (glow u) = 1 ∧ k.log.All .sub R := by
  classical
  refine ⟨(t.see (den P ^ d))⁻¹ • affMat d (proj P _) 0, ?_, ?_⟩
  · have ne : t.see (den P ^ d) ≠ 0 :=
      (map_ne_zero t.see).mpr (pow_ne_zero d (den_ne _))
    rw [see_momentMap,Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ ne, ← affMat_mul_linear,
      ← proj_map P t.see, ← Matrix.map_mul, proj_left,
      Matrix.map_one _ (map_zero _) (map_one _), affMat_one]
  · rw [map_pow,see_den,← inv_pow, ← proj_map P (constGerm u (A:=ℂ)), ← map_affMat_linear]
    have hp : k.log.Sub (((glow u t.p)⁻¹)^d) :=
      Subring.pow_mem k.log.subRing (x:=(glow u t.p)⁻¹) t.p_inv d
    exact fun i j => hp.mul (k.log.sub_const _)

lemma map_evalColumn_zero {R S : Type*} [CommRing R] [CommRing S]
    {I : Type*} (d : ℕ) (f : R →+* S) :
    (evalColumn d (0 : I → R)).map f = evalColumn d 0 := by
  rw [map_evalColumn, show f ∘ (0 : I → R) = 0 from funext fun _ => map_zero _]

lemma momentMap_evalColumn (d : ℕ) :
    ((momentMap d t.p t.W) * evalColumn d 0).map (glow u) =
      t.see (den P ^ d) • (evalColumn d 0).map (constGerm u (A:=ℂ)) := by
  rw [Matrix.map_mul, see_momentMap, map_evalColumn_zero, map_evalColumn_zero, Matrix.smul_mul]
  congr 1
  ext i j
  change (affMat _ _ _ *ᵥ evalVec d _) i = evalVec d 0 i
  rw [affMat_mulVec_evalVec,mulVec_zero,zero_add]

variable [DecidableEq ι]
    {d b m : ℕ} {X : Profile u (Mon (Option ι) d)}

lemma from_lower (h : t.Fits k s) (p : JetProfile y z m b X) :
    (oneRow u b d).Arrow k s X (momentMap d t.p t.W * evalColumn d 0) := by
  refine Profile.Arrow.strict ((t.small_momentMap d h).mul ?_) (via_wt (fun i _ => (p.weight i).1)) ?_
    (via_deg (fun i _ => (p.dormant i).2))
  · rw [← map_evalColumn_zero d (constGerm u (A:=ℤ))]
    exact .constGerm _
  obtain ⟨F,act,eval,-⟩ := p.steps
  rw [momentMap_evalColumn,act]
  apply Flags.arrow_smul
  intro i j inv
  rw [Frame.Twist, show (oneRow u b d).act.mat = 1 from rfl, Matrix.mul_one]
  apply Flags.mem_map eval (constGerm u) i
  change -(F.degree i : ℤ) - -((0:ℕ):ℤ) < 0 at inv
  change 0 < F.degree i
  omega

lemma into_flat (h : t.Fits k s) (p : JetProfile y z m b X)
    {A : Frame (Mon (Option ι) d) K}
    (hA : TwoStep (jetPreimage y z (z none) d m) m A) :
    X.Arrow k s (flat (b+d) b ((A.map P.lift).map t.see)) 1 := by
  refine ⟨.sub_one, via_wt (fun _ j => (p.weight j).2), ?_,
    fun _ j lt => ((p.dormant j).1.not_gt lt).elim⟩
  obtain ⟨F,act,-,good⟩ := p.steps
  rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
  intro i j inv
  exact override K.val.toRingHom F (by rw [P.adv.tau]; exact good)
    A hA (t.see.comp P.lift) (t.close h.high) i j inv

variable [DecidableEq J]

lemma pull_flat (h : t.Fits k s) (w e : ℕ)
    {A : Frame (Mon (Option ι) d) P.M}
    {B : Frame (Mon J d) P.M}
    (inj : B.Inj A ((den P ^ d) • affMat d P.Q 0)) :
    (flat w e (B.map t.see)).Inj k s (flat w e (A.map t.see)) (momentMap d t.p t.W) := by
  refine ⟨Profile.Arrow.strict (t.small_momentMap d h) (via_wt (fun _ _ => le_rfl)) ?_
    (via_deg (fun _ _ => le_rfl)), ?_, ?_⟩
  · rw [as_seen]
    exact Flags.arrow_map inj.1 _
  · rw [as_seen]
    obtain ⟨R,arr,left⟩ := inj.2
    refine ⟨R.map t.see, ?_, fun _ _ => t.mild h _, Flags.arrow_map arr _⟩
    rw [← Matrix.map_mul,left,Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨R,left,sub⟩ := t.split_momentMap d k
    exact ⟨R,left,sub,via_wt (fun _ _ => le_rfl), via_deg (fun _ _ => le_rfl)⟩

end Focus

public theorem proveCertificates : Certificates := by
  intro ι J _ _ _ _ K y z U P floor h0
  obtain ⟨d,m,tune⟩ := exists_gapParameters (card (Option ι)) h0
  refine ⟨d,m,tune.d_pos,tune.le,?_⟩
  obtain ⟨M,hM,hd,hm⟩ := tune.shape
  obtain ⟨A,B,crease,width,inj⟩ := twoStep_gap (y:=y) (z:=z)
    P.lift (P.adv.z_ne none)
    (by rw [P.adv.trdeg]; exact_mod_cast (by simp : card ι < card (Option ι)))
    P.Q _ (Focus.proj_left P)
    (by rw [sup_comm,Matrix.range_mulVecLin]; exact P.transverse)
    M hM hd hm (pow_ne_zero d (Focus.den_ne P))
  intro D u t k s N b X h mN bd poin
  have bn : b ≤ N := (Nat.le_add_right b d).trans bd
  refine ⟨_, _, _, ?_, ?_, tame_oneRow bd, t.into_flat h poin crease,
    t.pull_flat h _ _ inj, t.from_lower h poin, fun _ => price_flat tune mN bd width⟩
  · exact tame_flat bd bn (fun i => (crease.le i).trans mN)
      (fun _ _ => t.mild h _) (fun _ _ => t.mild h _)
  · exact tame_flat bd bn (fun i => (width.1 i).trans mN)
      (fun _ _ => t.mild h _) (fun _ _ => t.mild h _)

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
