module

public import OAI.NumberTheory.RankCircuits.WAPI
public import OAI.NumberTheory.RankCircuits.W.Xi
public import OAI.NumberTheory.RankCircuits.W.Mesh

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open W Set Filter Topology
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {F : Frame S} {U : Set F.M}
  {f : α → Ainf p} {n : ℕ} {e : ℝ}

private def con (r : Cp p) : Word S (Cp p) α := .leaf fun _ => r

private lemma eval_con (w : World S p α) (r) :
    w.x.eval (con r) = algebraMap (Cp p) w.M.A r :=
  w.x.val.commutes r

private lemma pow_word (v : Word S (Cp p) α) (k : ℕ) :
    ∃ z, ∀ w : World S p α, w.x.eval z = w.x.eval v ^ k := by
  induction k with
  | zero => exact ⟨con 1,fun w => by rw [eval_con,map_one,pow_zero]⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨.mul z v,fun w => by rw [Model.Symbol.eval,h,pow_succ]⟩

private abbrev QuotientOf (F : Frame S) (U : Set F.M) (f : α → Ainf p) (n : ℕ)
    (w : World S p α) (y : W p w.M.A) :=
  w.proj F U f = scalar w.M.A (xi p) ^ n * y


private lemma tail_word (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n i : ℕ) (j : ℤ) (hj : j < 0) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      w.x.eval v = ghost j (D^[i] y) := by
  induction i generalizing j with
  | zero =>
    refine ⟨.mul (con (ghost j (xi p) ^ n)⁻¹)
      (.cut F _ (hu.smul (Model.scale_pos p j)) (.leaf (fun a => ghost j (f a)))), ?_⟩
    intro w y hy
    rw [Model.Symbol.eval,eval_con,Model.Symbol.eval,Model.Symbol.eval,
      ← w.x.ghost_wval,← w.M.ghost_e F hu]
    change _ * ghost j (w.proj F U f) = _
    rw [hy,map_mul,map_pow,ghost_scalar,← map_pow (algebraMap _ _),← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n (xi_ghost_ne hj.ne)),map_one,one_mul]
    rfl
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih j hj
    obtain ⟨u,hu⟩ := ih (j + -1) (by omega)
    obtain ⟨z,hz⟩ := pow_word u p.val
    refine ⟨.mul (con (p.val : Cp p)⁻¹) (.add v (.mul (con (-1)) z)), ?_⟩
    intro w y hy
    simp only [Model.Symbol.eval,eval_con,hz,hv _ _ hy,hu _ _ hy,Function.iterate_succ_apply']
    rw [ghost_eq _ (D _),seq_D,ghost_eq,ghost_eq]
    simp [delta,shift,Algebra.smul_def,sub_eq_add_neg]


local notation "r" => (p.val : ℝ)⁻¹

private lemma telescope (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p)
    (n m i : ℕ) :
    ∃ v, ∀ w y, QuotientOf F U f n w y →
      ‖ghost 0 (D^[i] y) - w.x.eval v‖ ≤ r ^ m := by
  induction m generalizing i with
  | zero =>
    refine ⟨con 0,fun w y hy => ?_⟩
    rw [eval_con,map_zero,sub_zero,pow_zero]
    exact norm_ghost_le ..
  | succ m ih =>
    obtain ⟨u,hu'⟩ := tail_word F hu f n i (-1) (by decide)
    obtain ⟨z,hz⟩ := pow_word u p.val
    obtain ⟨v,hv⟩ := ih (i+1)
    refine ⟨.add z (.mul (con p.val) v), ?_⟩
    intro w y hy
    have h := congrArg (ghost 0) (D_spec (D^[i] y))
    rw [map_mul,map_natCast,map_sub,map_pow,ghost_phi,zero_add] at h
    rw [Model.Symbol.eval,Model.Symbol.eval,eval_con,map_natCast,hz,hu' _ _ hy,
      ← sub_sub, ← h, ← mul_sub, norm_p_mul, ← Function.iterate_succ_apply' D, pow_succ']
    exact mul_le_mul_of_nonneg_left (hv _ _ hy) (by positivity)


private lemma quotient_support (hu : IsCell U) {y} (hy : QuotientOf F U f n w y) :
    w.M.act.e F U (ghost 0 y) = ghost 0 y := by
  have h : w.M.wact.e F U y = y := by
    apply ((xi_regular (p:=p)).pow n).left
    beta_reduce
    rw [← hy,← map_pow,← w.M.algebraMap_apply,← Algebra.smul_def,← map_smul,
      Algebra.smul_def,w.M.algebraMap_apply,map_pow,← hy]
    exact w.M.wact.idempotent F hu _
  simpa only [w.M.ghost_e F hu,zpow_zero,one_smul] using congrArg (ghost 0) h

private lemma step (F : Frame S) {U} (hu : IsCell U) (f : α → Ainf p) (n : ℕ) :
    ∃ v : ℕ → Word S (Cp p) α, ∀ (w : World S p α) (C : ℝ), 1 ≤ C →
      (w.Xi (n+1) F U f ↔ w.Xi n F U f ∧
        ∀ m : ℕ, w.N ((v m).cut F U hu) ≤ C * r ^ m) := by
  choose v hv using fun m => telescope F hu f n m 0
  refine ⟨v,fun w C hC => ?_⟩
  have approx (m : ℕ) (y) (hy : QuotientOf F U f n w y) :
      ‖ghost 0 y - w.x.eval ((v m).cut F U hu)‖ ≤ C * r ^ m := by
    rw [← quotient_support hu hy,Model.Symbol.eval,← map_sub]
    exact ((w.M.contraction F hu _).trans (hv m w y hy)).trans (le_mul_of_one_le_left
      (by positivity) hC)

  rw [Xi,pow_succ]
  constructor
  · rintro ⟨z,hz⟩
    rw [mul_assoc] at hz
    refine ⟨⟨_,hz⟩,fun m => ?_⟩
    simpa [xi_ghost_zero,N] using approx m _ hz
  · rintro ⟨⟨y,hy⟩,h⟩
    rw [hy]
    apply mul_dvd_mul_left
    rw [xi_dvd,← norm_le_zero_iff]
    have t := (inv_pow_tendsto p).const_mul C
    rw [mul_zero] at t
    apply ge_of_tendsto' t
    intro m
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (approx m y hy) (h m))

lemma Shift.bound (hs : w.Shift w' e) (hu : IsCell U) (hb : HBd U) :
    ∃ C ≥ 1, ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U hu) ≤ C * w.N (v.cut F U hu) := by
  obtain ⟨a,b,h⟩ := hb
  let c := max 0 (max (e*a) (e*b))
  refine ⟨Real.exp c, Real.one_le_exp_iff.mpr (le_max_left ..), hs F U hu ⟨a,b,h⟩ c ?_⟩
  intro q hq
  apply le_max_of_le_right
  rcases le_total e 0 with g|g
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (h hq).1.le g)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h hq).2.le g)


lemma Shift.carry (hs : w.Shift w' e) : w.Carries id w' id where
  zero F U hu hb f := by
    rw [proj_eq_zero_iff w F hu,proj_eq_zero_iff w' F hu]
    intro h j
    have t := Model.scale_pos p j
    obtain ⟨C,hC,g⟩ := hs.bound (hu.smul t) (hb.smul t)
    exact le_antisymm ((g _).trans (by rw [h j,mul_zero])) (norm_nonneg _)
  xi n F U hu hb f := by
    induction n with
    | zero => simp [Xi]
    | succ n ih =>
      obtain ⟨v,h⟩ := step F hu (f ∘ id) n
      obtain ⟨C,hC,g⟩ := hs.bound hu hb
      rw [h w 1 le_rfl,h w' C hC]
      rintro ⟨hx,hv⟩
      exact ⟨ih hx,fun m => (g _).trans (mul_le_mul_of_nonneg_left
        (by simpa using hv m) (zero_le_one.trans hC))⟩

lemma xi_closure (hu : IsCell U) {s : Set (World S p α)} (hc : w.N ∈ closure (N '' s))
    (hs : ∀ u ∈ s, u.Xi n F U f) :
    w.Xi n F U f := by
  induction n with
  | zero => simp [Xi]
  | succ n ih =>
    obtain ⟨v,h⟩ := step F hu f n
    simp only [fun w => h w 1 le_rfl] at hs ⊢
    refine ⟨ih (fun u hu => (hs u hu).1), fun m => ?_⟩


    refine closure_minimal ?_ (isClosed_le (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,hu,rfl⟩
    exact (hs u hu).2 m

lemma carries_closure {β X : Type} {x : α → X} {y : β → X} {w' : World S p β}
    (hc : w'.N ∈ closure (N '' {u | w.Carries x u y})) :
    w.Carries x w' y where
  zero F U hu hb l h := by
    rw [proj_eq_zero_iff w' F hu]
    intro j
    refine closure_minimal ?_ (isClosed_eq (continuous_apply _) continuous_const) hc
    rintro _ ⟨u,(g : w.Carries _ _ _),rfl⟩
    exact (proj_eq_zero_iff u F hu _).mp (g.zero F U hu hb l h) j
  xi n F U hu hb l h :=
    xi_closure hu hc fun _ (g : w.Carries _ _ _) => g.xi n F U hu hb l h

end OAI.NumberTheory.RankCircuits.Spectrum.World
