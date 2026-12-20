module

public import OAI.NumberTheory.ShaFiniteness.Seed.Cheap
import OAI.NumberTheory.ShaFiniteness.Section.Monomials
import OAI.NumberTheory.ShaFiniteness.Section.Operations
import OAI.NumberTheory.ShaFiniteness.Section.Split
import OAI.NumberTheory.ShaFiniteness.Green.Scale
import OAI.NumberTheory.ShaFiniteness.Twist.Hard

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

/-- Enlarge by a conjugate field. -/
abbrev joinConj (K : Amb) (g : AutC) : Amb :=
  K ⊔ K.map g.toRingHom.toRatAlgHom

variable {ι : Type*} {E : Geo} {p : Nat.Primes} {K : Amb}
  {d k : ℕ} {C H H' W : ℝ} {f b : Pt → ℂ}

private abbrev mv (E : Geo) (g : AutC) := conjFn (fun σ => E.auto σ) g

private lemma fee_mv (E : Geo) (f : Pt → ℂ) (g : AutC) (d : ℕ) (w : World) (P) :
    feeS E 1 d w (mv E g f) P = feeS E 1 d (wact w g) f (E.auto g⁻¹ P) := by
  rw [feeS,feeS,one_smul,one_smul,v_wact,green_wact,E.auto_inv,
    AddEquiv.apply_symm_apply, ← E.auto_inv]
  rfl

private lemma move [NumberField K]
    {A : Pad p → ι → Pt}
    (hf : Tight E K A k d H f) (g : AutC)
    {V : Pt} (hV : V ∈ Defined E (joinConj K g))
    (hA : ∀ (e : Pad p) i, E.auto g (A (g.trans e) i) = A e i + V)
    (S : Finset Nat.Primes) (hgood : ∀ q ∉ S, E.Good q)
    (hW : adelicCost (joinConj K g) + (2*d : ℕ) * height E V + ∑ q ∈ S, log q.val ≤ W)
    (hb : Cheap E (joinConj K g) d H' b)
    (P : Pt) (hp : f (E.auto g⁻¹ (P+V)) ≠ 0) (hp' : b (P-V) ≠ 0) :
    ∃ s, Tight E (joinConj K g) A k (2*d) (W + (H + H')) s ∧ s P ≠ 0 := by
  let S₀ := pairS E d V (mv E g f) b
  obtain ⟨z,hz,hne,hscale⟩ := green_scale S hgood hV (2*d)
  have he (w Q) :
      feeS E 1 (2*d) w (z • S₀) Q ≤ exp (winf W w) *
        (feeS E 1 d (wact w g) f (E.auto g⁻¹ (Q+V)) * feeS E 1 d w b (Q-V)) := by
    rw [feeS_smul, ← fee_mv, ← feeS_pairS, mul_comm (feeS E 1 (2*d) w S₀ Q)
      (green E w V ^ _), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (feeS_nonneg ..)
    refine (hscale w).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (pow_nonneg (green_pos ..).le _))
    cases w
    · exact hW
    · exact le_rfl
  have hfin {q} (e : Pad q) (Q) :
      feeS E 1 (2*d) (.fin e) (z • S₀) Q ≤
        feeS E 1 d (.fin (g.trans e)) f (E.auto g⁻¹ (Q+V)) := by
    refine (he _ _).trans ?_
    rw [winf,wbase,exp_zero,one_mul]
    exact mul_le_of_le_one_right (feeS_nonneg ..) (hb.fin e _)
  refine ⟨z • S₀, ⟨⟨?_, ?_, fun e Q => (hfin e Q).trans (hf.fin _ _), ?_⟩, ?_⟩, ?_⟩
  · exact Submodule.smul_mem _ _ (Sects.pairS (Sects.conj hf.mem g) hb.mem V)
  · exact Covariant.smul (covariant_pairS d hV
      (Covariant.mono (Covariant.conj_map hf.cov E.auto_mul g) le_sup_right) hb.cov) hz
  · intro σ Q
    refine (he _ _).trans ?_
    rw [exp_add W,exp_add H]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf.arch (g.trans σ) _) (hb.arch σ _) (feeS_nonneg ..) (exp_pos _).le)
      (exp_pos _).le
  · intro e i Q hQ
    apply (hfin e Q).trans (hf.disk _ i _ ?_)
    have hi : PadIso (g.trans e) e g := fun _ => rfl
    rwa [← dst_auto hi, hA, E.auto_inv, AddEquiv.apply_symm_apply, dst,
      add_sub_add_right_eq_sub]
  · rw [Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hne ?_
    exact (pairS_eq_zero ..).not.mpr (not_or.mpr
      ⟨(map_ne_zero_iff _ g.injective).mpr hp,hp'⟩)

variable {T : Twist E} {U : Pt} {t : ι → Pt}

/-- One conjugation suffices after charging with a squared-cardinality
hardness threshold. `F` may be taken to be a grid field. -/
lemma span_moved [NumberField K]
    (hc : CheapSpan E C) (hU : T.Defined K U)
    (hf : Tight E K (pins (p := p) T U 1 t) k d H f) (hne : f ≠ 0)
    {r : ℝ} (hh : T.Hard r) (F : Amb) [NumberField F]
    (ht : ∀ i, t i ∈ Defined E F)
    (hr : (d:ℝ) * d * finrank ℚ F < r)
    (S : Finset Nat.Primes) (hgood : ∀ q ∉ S, E.Good q)
    (hw : 0 ≤ W)
    (hW : ∀ g, adelicCost (joinConj K g) + (2*d : ℕ) * height E (U - T.twist g U) +
      ∑ q ∈ S, log q.val ≤ W)
    (hd : 2 ≤ d) (n : ℕ) (hn : 2*d < n) :
    ∃ g, TightSpan E (joinConj K g) (pins (p := p) T U 1 t) k (2*d + n)
      (W + (H + C*d) + C*n) := by
  classical
  obtain ⟨R,hR,-⟩ := Sects.factor_one hf.mem hne (.inf 1)
  let Z := Finset.univ.image (fun i => U + R i)
  have hzcard : (Z.card : ℝ) ≤ d := by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hz (P) (h : f P = 0) : U + P ∈ Z := by
    obtain ⟨i,rfl⟩ := (hR P).mp h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨g,hg,hdis⟩ := hh.disjoint F Z Z (lt_of_le_of_lt (by gcongr) hr)
  let V := U - T.twist g U
  have hV : V ∈ Defined E (joinConj K g) :=
    (hU.mono le_sup_left).sub ((hU.twist g).mono le_sup_right)
  refine ⟨g, hc.pencil ?_ (by omega) hn⟩
  intro P
  by_cases hp : f P = 0
  · have hmove : f (E.auto g⁻¹ (P+V)) ≠ 0 := by
      intro h
      apply hdis _ (hz _ h)
      rw [T.twist_add,E.auto_inv,AddEquiv.apply_symm_apply,
        show T.twist g U + (P + V) = U + P by dsimp [V]; abel]
      exact hz P hp
    obtain ⟨b,hb,hp'⟩ := hc.free (joinConj K g) hd (P-V)
    refine move hf g hV ?_ S hgood (hW g) hb P hmove hp'
    intro e i
    rw [auto_pins (show PadIso (g.trans e) e g from fun _ => rfl)
      _ _ (ht i g hg), one_smul]
  obtain ⟨b,hb,hp'⟩ := hc.free K hd P
  refine ⟨f*b, ?_, mul_ne_zero hp hp'⟩
  rw [two_mul]
  exact (hf.mul hb).mono le_sup_left (le_add_of_nonneg_left hw)

end Seed
end OAI.NumberTheory.ShaFiniteness
