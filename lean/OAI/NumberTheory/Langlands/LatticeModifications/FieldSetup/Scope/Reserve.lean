module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Shim

/-! # Period thickness through a compact finite range -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Matrix Period Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  (p : Nat.Primes)

def stock (k : FinGL S.n F) : Period S.Main :=
  { (fromAdele (S.absAdele k 0 0)).atP (S.Wp p k) with real := 1 }

variable [HaveRep]

lemma stock_away (k) (q : Nat.Primes) (h : q.val ≠ p.val) :
    (stock S p k).fin q = S.Wp q k * S.shearP q := by
  dsimp only [stock]
  rw [fin_atP_of_ne _ _ h]
  exact S.absWp q S.rep.split ..


omit [HaveRep] in
lemma stock_fin (k) : (stock S p k).fin p = S.Wp p k := by
  simp [stock]

omit [HaveRep] in
private lemma close_level (b : Subgroup (MGL S.n (Adele F))) (hb : LevelOK b)
    (k : FinGL S.n F) :
    ∀ᶠ j in 𝓝 k, ((k⁻¹*j : FinGL S.n F) : MGL ..) ∈ b :=
  (hb.isOpen.preimage (continuous_const (y := k⁻¹) |>.mul
    continuous_id')).mem_nhds (x := k) (by simp)

private lemma stock_neighbor (k j : FinGL S.n F)
    (he : k.val⁻¹ * j.val ∈ S.b) (q : Nat.Primes) (h : q.val ≠ p.val) :
    lat ((stock S p k).fin q) = lat ((stock S p j).fin q) := by
  have e := (lat_shear_iff (S := S) q (k.val⁻¹ * j.val)).mpr
    (((S.rep.guild.mem _).mp he).2 q)
  have e' := (lat_mul_eq_mul (d := S.Wp q k)).mpr e
  rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left] at e'
  rwa [stock_away _ _ _ q h,stock_away _ _ _ q h]

lemma stock_match (k : FinGL S.n F) :
    ∀ᶠ j in 𝓝 k, (stock S p k).Match (stock S p j) 1 := by
  have hc : Continuous fun j : FinGL S.n F => (S.Wp p j).val :=
    (Units.continuous_val.comp (S.W.continuous.comp continuous_subtype_val)).matrix_map
      (Adele.continuous_padic _)
  have hc' : Continuous fun j : FinGL S.n F => S.Wp p j := by
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    simp_rw [← map_inv]
    exact hc.comp continuous_inv
  filter_upwards [
    ((isOpen_lat_eq (S.Wp p k)).preimage hc').mem_nhds (x := k) rfl,
    close_level S _ S.rep.guild.toLevelOK k]
    with j hj he
  intro q _
  rw [map_one,one_mul]
  by_cases h : q = p
  · subst q
    rw [stock_fin,stock_fin]; exact Eq.symm hj
  exact stock_neighbor S p k j he ⟨q,Fact.out⟩ h


def depot : ∀ b, FinGL S.n F → Period (S.Idx b)
  | none => stock S p
  | some _ => fun _ => std _

omit [HaveRep] in
lemma depot_real (b k) : (depot S p b k).real = 1 := by cases b <;> rfl

lemma depot_match (b) (k : FinGL S.n F) :
    ∀ᶠ j in 𝓝 k, (depot S p b k).Match (depot S p b j) 1 := by
  cases b
  · exact stock_match ..
  · exact .of_forall fun _ => Match.refl _

lemma depot_thick (b) {K} (hK : IsCompact K) :
    ∃ C, ∀ k ∈ K, (depot S p b k).Thick C := by
  refine hK.induction_on (p := fun T => ∃ C, ∀ k ∈ T, (depot S p b k).Thick C)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · intro _ _ h ht
    obtain ⟨C,hC⟩ := ht
    exact ⟨C,fun _ hk => hC _ (h hk)⟩
  · intro _ _ h g
    obtain ⟨C,hC⟩ := h
    obtain ⟨D,hD⟩ := g
    refine ⟨max C D,fun k hk => Or.elim hk (fun ha => (hC _ ha).mono (le_max_left ..))
      (fun ha => (hD _ ha).mono (le_max_right ..))⟩
  · intro k _
    obtain ⟨C,hC⟩ := (depot S p b k).exists_thick
    refine ⟨{j | (depot S p b k).Match (depot S p b j) 1},
      mem_nhdsWithin_of_mem_nhds (depot_match ..), 1*C, fun j hj =>
      Match.thick hj ?_ ?_ hC⟩ <;> simp [Period.trans,depot_real]

variable {S p}

lemma Wp_finite (S : FieldSetup F) (q g) :
    S.Wp q (finite g) = S.Wp q g :=
  S.Wp_congr _ S.rep.split (fun _ => eval_finite ..)

lemma depot_path {l : S.Scope p} {a s} (X : l.Plate a s) (d b) :
    (depot S p b (finite X.h)).Match (X.period d b 0) 1 := by
  intro q _
  rw [map_one,one_mul,Plate.period,Plate.rung,zpow_zero,one_mul]
  by_cases h : q = p
  · subst q
    rw [fin_atP]
    cases b
    · rw [depot,stock_fin,Wp_finite]
      rfl
    · rfl
  let q' : Nat.Primes := ⟨q,Fact.out⟩
  rw [fin_atP_of_ne _ _ h]
  cases b
  · erw [depot,stock_away _ _ _ q' h,Wp_finite,X.main_fin d q']
  · erw [Plate.aux_fin]
    rfl


public lemma reserve (l : S.Scope p) {K} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ {a s} (X : l.Plate a s), finite X.h ∈ K →
      ∀ d b {L},
        ‖(X.traj d b).Λ.real.val‖ ≤ L →
        ‖((X.traj d b).Λ.real⁻¹).val‖ ≤ L →
        (X.period d b 0).Thick (L * C) := by
  choose c hc using fun b => depot_thick S p b hK
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C, by positivity, fun X hk d b L h h' => (depot_path X d b).thick ?_ ?_
    ((hc b _ hk).mono ((hC (Set.mem_range_self b)).trans (le_max_right ..)))⟩
  · rw [Period.trans,map_one,depot_real,inv_one,mul_one,mul_one]; exact h
  · rw [Period.trans,map_one,depot_real,inv_one,mul_one,mul_one]; exact h'

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (p)

def shift (z : ℤ) (P : Period ι) : Period ι :=
  P.atP (uniform p ι ^ z * P.fin p)

omit [HaveRep] in
lemma shift_match (z : ℤ) {P Q : Period ι} (h : P.Match Q 1) :
    (shift p z P).Match (shift p z Q) 1 := by
  intro q _
  have hh := h q
  rw [map_one,one_mul] at hh ⊢
  rw [shift,shift]
  by_cases he : q = p
  · subst q
    rw [fin_atP,fin_atP,lat_mul_eq_mul]; exact hh
  rw [fin_atP_of_ne _ _ he,fin_atP_of_ne _ _ he]; exact hh

end

lemma shift_bases (S : FieldSetup F) (p : Nat.Primes) (z : ℤ)
    {K} (hK : IsCompact K) :
    ∃ D : Set (GL S.Main ℚ), D.Finite ∧ ∀ k ∈ K, ∃ d ∈ D, (std S.Main).Match
      (shift p z (depot S p none k)) d := by
  refine hK.induction_on (p := fun T => ∃ D : Set (GL S.Main ℚ), D.Finite ∧ ∀ k ∈ T,
    ∃ d ∈ D, (std S.Main).Match (shift p z (depot S p none k)) d)
    ⟨∅, Set.finite_empty, by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨D,hD,hd⟩; exact ⟨D,hD,fun k hk => hd k (h hk)⟩
  · rintro _ _ ⟨D,hD,hd⟩ ⟨E,hE,he⟩
    refine ⟨D ∪ E,hD.union hE,?_⟩
    rintro k (hk|hk)
    · obtain ⟨x,hx,h⟩ := hd k hk; exact ⟨x,.inl hx,h⟩
    · obtain ⟨x,hx,h⟩ := he k hk; exact ⟨x,.inr hx,h⟩
  · intro k _
    obtain ⟨d,hd⟩ := (shift p z (depot S p none k)).exists_match
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (depot_match S p none k),
      {d},Set.finite_singleton _, fun j hj => ⟨d,rfl,?_⟩⟩
    simpa using (shift_match p z hj).mul hd

public lemma reserve_bases (l : S.Scope p) {K} (hK : IsCompact K) (z : ℤ) :
    ∃ D : Set (GL S.Main ℚ), D.Finite ∧
      ∀ {a s} (X : l.Plate a s), finite X.h ∈ K →
        ∀ c, ∃ d ∈ D, (std S.Main).Match (X.period c none z) d := by
  obtain ⟨D,hD,hd⟩ := shift_bases S p z hK
  refine ⟨D,hD,fun X hk c => ?_⟩
  obtain ⟨d,hm,h⟩ := hd _ hk
  refine ⟨d,hm,?_⟩
  have hh := (shift_match p z (depot_path X c none)).mul h
  rw [one_mul] at hh
  intro q _
  specialize hh q
  rw [shift,Plate.period,fin_atP, Plate.rung,zpow_zero,one_mul] at hh
  rw [Plate.period, Plate.rung]
  by_cases he : q = p
  · subst q
    rwa [fin_atP] at hh ⊢
  rw [fin_atP_of_ne _ _ he,fin_atP_of_ne _ _ he] at hh
  rwa [fin_atP_of_ne _ _ he]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
