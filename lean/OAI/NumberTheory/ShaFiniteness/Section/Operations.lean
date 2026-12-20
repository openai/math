module
public import OAI.NumberTheory.ShaFiniteness.Section.Basic
public import OAI.NumberTheory.ShaFiniteness.Adelic.Sections

/-!
# Basic examples and paired translations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable (E : Geo)

open Classical in
def sigmaS (P : Pt) : ℂ := if P = 0 then 0 else 1

lemma Sects_sigmaS : sigmaS ∈ Sects E 1 1 := by
  rw [mem_Sects]
  refine E.T.sec_sigma.congr fun x => ?_
  rcases eq_or_ne (pr x) 0 with h|h
  · simp [raiseS_apply,sigmaS,h]
  · simp [raiseS_apply,sigmaS,h,E.T.lead_of_ne h]

lemma covariant_sigmaS (K) : Covariant (fun g => E.auto g) K sigmaS := by
  intro g hg P
  by_cases h : P = 0 <;>
    simp [sigmaS,map_eq_zero_iff _ (E.auto g).injective,h]

@[simp] lemma feeS_sigmaS (w P) :
    feeS E 1 1 w sigmaS P = E.delta w P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp [feeS,sigmaS]
  · simp [feeS,sigmaS,h,green_of_ne E w h]

lemma Sects_sigmaS_pow (d : ℕ) : sigmaS ^ d ∈ Sects E 1 d := by
  simpa using Sects.pow (Sects_sigmaS E) d

lemma feeS_sigmaS_pow (d : ℕ) (w P) :
    feeS E 1 d w (sigmaS ^ d) P = E.delta w P ^ d := by
  simpa using feeS_pow E 1 1 w d sigmaS P

open Classical in
def xS (P : Pt) : ℂ := if P = 0 then 1 else E.T.x P

lemma Sects_xS : xS E ∈ Sects E 1 2 := by
  rw [mem_Sects]
  refine E.T.sec_X.congr fun x => ?_
  rcases eq_or_ne (pr x) 0 with h|h
  · rw [raiseS_apply,one_smul,E.T.lead_of_period h,E.T.X_period h,eps_sq h]
    simp [xS,h]
  · rw [raiseS_apply,one_smul,E.T.lead_of_ne h,E.T.X_of_ne h]
    simp [xS,h,mul_comm]

lemma covariant_xS (K) : Covariant (fun g => E.auto g) K (xS E) := by
  intro g hg P
  by_cases h : P = 0 <;>
    simp [xS,E.auto_x,map_eq_zero_iff _ (E.auto g).injective,h]

lemma feeS_xS (w P) : feeS E 1 2 w (xS E) P ≤ E.slack w := by
  rcases eq_or_ne P 0 with rfl|h
  · simpa [feeS,xS] using E.one_le_slack w
  · rw [feeS,one_smul,xS,ite_eq_right h,green_of_ne E w h,mul_comm]
    exact (E.delta_xy ..).1

lemma feeS_xS_unit {w} [Mist.Ultra w.v] {P} (hp : E.rho w P < 1) :
    feeS E 1 2 w (xS E) P = 1 := by
  rcases eq_or_ne P 0 with rfl|h
  · simp [feeS,xS]
  · rw [feeS,one_smul,xS,ite_eq_right h,green_of_ne E w h,E.delta_small w hp]
    mist only [E.rho_x w h,hp]

lemma exists_xS_even {d : ℕ} (hd : Even d) (K : Amb) :
    ∃ f ∈ Sects E 1 d, Covariant (fun g => E.auto g) K f ∧
      ∀ (p : Nat.Primes), E.Good p → ∀ (e : Pad p) P,
        feeS E 1 d (.fin e) f P ≤ 1 ∧
        (E.delta (.fin e) P < 1 → feeS E 1 d (.fin e) f P = 1) := by
  obtain ⟨k,rfl⟩ := hd
  rw [← mul_two]
  refine ⟨_, Sects.pow (Sects_xS E) k, fun g hg P => ?_, ?_⟩
  · rw [Pi.pow_apply,Pi.pow_apply,covariant_xS E K g hg,map_pow]
  intro p hp e P
  rw [feeS_pow,E.delta_good e hp]
  have h := feeS_xS E (.fin e) P
  rw [E.slack_good e hp] at h
  exact ⟨pow_le_one₀ (feeS_nonneg ..) h, fun h => by rw [feeS_xS_unit E h, one_pow]⟩

variable (d : ℕ)

/-- Paired translation. -/
def pairS (A : Pt) (f g : Pt → ℂ) (P : Pt) :=
  f (P+A) * g (P-A) * chord E P A ^ d

@[simp] lemma pairS_eq_zero (A f g P) :
    pairS E d A f g P = 0 ↔ f (P+A) = 0 ∨ g (P-A) = 0 := by
  simp [pairS]

lemma feeS_pairS (w A f g P) :
    feeS E 1 (2*d) w (pairS E d A f g) P * green E w A ^ (2*d) =
    feeS E 1 d w f (P+A) * feeS E 1 d w g (P-A) := by
  simp only [feeS,one_smul,pairS,map_mul,map_pow,pow_mul]
  rw [mul_mul_mul_comm (w.v (f _)) (_ ^ d) (w.v (g _)),
    ←mul_pow (green E w (P+A)),green_chord]
  ring

variable {E d} {f g : Pt → ℂ}

lemma Sects.pairS (hf : f ∈ Sects E 1 d) (hg : g ∈ Sects E 1 d) (A) :
    OAI.NumberTheory.ShaFiniteness.pairS E d A f g ∈ Sects E 1 (2*d) := by
  obtain ⟨a,rfl⟩ := pr_surjective A
  rw [mem_Sects] at *
  refine ((((hf.translate a).mul (hg.translate (-a))).div_const
    (E.T.lead a ^ (2*d))).adjust (by push_cast;ring) (by simp)).congr fun x => ?_
  simp only [raiseS_apply,one_smul,OAI.NumberTheory.ShaFiniteness.pairS,chord_pr,smul_neg,
    phase.neg_left,←sub_eq_add_neg,map_add,map_sub,pow_mul]
  mon_eq

lemma covariant_pairS (d) {K : Amb} {A} (hA : A ∈ Defined E K)
    (hf : Covariant (fun g => E.auto g) K f) (hg : Covariant (fun g => E.auto g) K g) :
    Covariant (fun g => E.auto g) K (pairS E d A f g) := by
  intro h hh P
  simp only [pairS,map_mul,map_pow,←hf h hh,←hg h hh,map_chord,map_add,map_sub,hA h hh]

end OAI.NumberTheory.ShaFiniteness
