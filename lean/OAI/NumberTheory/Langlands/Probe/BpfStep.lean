module

public import OAI.NumberTheory.Langlands.Probe.Slot
public import OAI.ArithmeticGeometry.Langlands.Slot.Bpf.SlotBpf
public import OAI.NumberTheory.Langlands.RankCube
public import OAI.NumberTheory.Langlands.Probe.Resolved

/-!
# Propagation via resolved cubes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory Cube

/-- Crude cost bound for propagation. We do not need polynomial growth. -/
def bpfCost (n : ℕ) (R : ℝ) := rCost (n+1) ^ (⌈R*n⌉₊ + 1)

lemma bpfCost_pos (n : ℕ) (R : ℝ) : 0 < bpfCost n R :=
  pow_pos (lt_of_lt_of_le zero_lt_one (rCost_one_le _)) _

/-- Iterate generation estimate in rational steps. -/
lemma iterate_bpf (f : ℚ → ℝ) (n : ℕ) {l : ℝ} {t u : ℚ} {R e : ℝ}
    (lt : l < t) (tu : t ≤ u) (bound : (u : ℝ) - t ≤ R * (t - l))
    (he : 0 ≤ e) (init : f t ≤ e)
    (step : ∀ s h : ℚ, t ≤ s → 0 ≤ h → s + h ≤ u →
      l ≤ ((s - n*h : ℚ) : ℝ) → ∀ a ≥ e, f s ≤ a → f (s+h) ≤ rCost (n+1) * a) :
    f u ≤ bpfCost n R * e := by
  let N := ⌈R*n⌉₊ + 1
  have pos : 0 < N := Nat.succ_pos _
  have m : R * n ≤ N := (Nat.le_ceil _).trans (by unfold N; simp)
  let h : ℚ := (u - t) / N
  have nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr tu) (by positivity)
  have eq : t + N*h = u := by unfold h; rw [mul_div_cancel₀ _ (by positivity)]; ring
  have small : (n : ℝ) * h ≤ t - l := by
    unfold h
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc _
      _ ≤ n * (R * (t - l)) := by gcongr
      _ = (t - l) * (R * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr lt.le)
  have loop (i : ℕ) (hi : i ≤ N) : f (t + i*h) ≤ rCost (n+1)^i * e := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have right : t + i.succ*h ≤ u := by rw [← eq]; gcongr
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at right ⊢
      rw [pow_succ', mul_assoc]
      apply step _ _ (le_add_of_nonneg_right (by positivity)) nonneg right _ _
        (le_mul_of_one_le_left he (one_le_pow₀ (rCost_one_le _)))
        (ih ((Nat.le_succ i).trans hi))
      push_cast
      have : (0:ℝ) ≤ i * h := by positivity
      linarith
  rw [← eq]
  exact loop _ le_rfl

namespace Bpf

variable {C A : TriCat.{0}}

/-- Cubes condition for a slot. -/
def Cubes (n : ℕ) (Γ : ℚ → C ⥤ A) : Prop :=
  ∀ x h : ℚ, 0 ≤ h → ∃ K : Vtx (n+1) ⥤ (C ⥤ A),
    (∀ s, K.obj s = Γ (x + level s * h)) ∧ ∀ B, Resolved (K.flip.obj B)


lemma slot_bpf (X : Slot.RatSlot) (n : ℕ)
    (exact : ∀ t, TriCat.Exact (X.Γ t)) (cubes : Cubes n X.Γ) :
    Slot.Bpf X (bpfCost n) where
  pos := bpfCost_pos n
  propagate {A B L l t u R f e} tri lt tu bound high low init := by
    have he : 0 ≤ e := (X.Q.r_nonneg _ _).trans init
    refine iterate_bpf (fun x => X.Q.r f ((X.Γ x).obj L)) n lt tu bound he init ?_
    obtain ⟨i,j,tri⟩ := tri
    intro s h ts hh right left a ha hs
    obtain ⟨K,val,res⟩ := cubes (s - n*h) h hh
    have pen (v : Vtx (n+1)) (hv : level v = n) :
        X.Q.r f ((K.obj v).obj L) ≤ a := by
      rwa [val, hv, sub_add_cancel]
    have cheap (v : Vtx (n+1)) (q : ℝ) (hq : q ≤ f - 1) :
        X.Q.r q ((K.obj v).obj B) ≤ a := by
      rw [X.Q.r_split q (X.Q.cut f _), X.Q.r_ge, zero_add, val]
      · refine (X.Q.r_le_mass q _).trans ((low _ ?_ ?_).trans ha)
        · refine left.trans ?_
          exact_mod_cast le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ level v * h)
        · calc _
            _ ≤ s - n*h + (n+1:ℕ)*h := by
              have := level_add_codim v
              have : level v ≤ n+1 := by omega
              gcongr
            _ ≤ _ := by push_cast; linarith
      · exact X.Q.high_ge (X.Q.high_mono (X.Q.cut _ _).high (by linarith))
    let v : Vtx (n+1) := fun _ => true
    have vh : level v = n+1 := by simp [level,v]
    have eq : K.obj v = X.Γ (s+h) := by rw [val, vh]; push_cast; congr 1; ring
    have ex : TriCat.Exact (K.obj v) := eq.symm ▸ exact (s+h)
    have highv : X.Q.High f ((K.obj v).obj A) := by
      rw [eq]
      exact high _ (by linarith) right
    obtain ⟨Z,z⟩ := X.Coef.exists_susp ((K.obj v).obj A)
    obtain ⟨g,g'⟩ := (ex tri).rot z
    have hz : X.Q.r f Z = 0 := X.Q.r_ge (X.Q.high_ge ((X.Q.high_susp z).mpr highv))
    rw [← eq, ← zero_add (_ * a), ← hz]
    exact (res B).r_le X.Q f v vh (K.flip.map j) a (he.trans ha) cheap pen g'

end Bpf

/-- Transport a basepoint estimate along probe restriction. -/
lemma bpf_of_restriction {X Y : Slot.RatSlot} {cost : ℝ → ℝ}
    (bpf : Slot.Bpf Y cost) {F : X.Act ⥤ Y.Act} (exact : TriCat.Exact F)
    (high : ∀ x p A, X.Q.High p ((X.Γ x).obj A) →
      Y.Q.High p ((Y.Γ x).obj (F.obj A)))
    (lower : ∀ x p B, X.Q.mass (X.Q.lower p ((X.Γ x).obj B)) =
      Y.Q.mass (Y.Q.lower p ((Y.Γ x).obj (F.obj B))))
    (rank : ∀ x p K, X.Q.r p ((X.Γ x).obj K) = Y.Q.r p ((Y.Γ x).obj (F.obj K))) :
    Slot.Bpf X cost where
  pos := bpf.pos
  propagate tri lt tu bound h l init := by
    rw [rank] at init ⊢
    refine bpf.propagate (tri.map exact) lt tu bound ?_ ?_ init
    · exact fun s a b => high _ _ _ (h s a b)
    · intro s a b
      rw [← lower]
      exact l s a b


open DG

/-- Cubes for evaluation on the univariate probe. -/
lemma probe_cubes (n : ℕ) (A : DGCat.{0}) [Stable A] :
    Bpf.Cubes (C := (cat ℚ (one n) A).triCat) (A := A.triCat) n
      (fun x => eval ℚ (one n) A (pt x)) := by
  intro x h hh
  let c := koszul (one n) (pt x) () hh
  refine ⟨c ⋙ panel ℚ (one n) A, fun s => ?_, fun B => ?_⟩
  · change (panel ..).obj ((koszul ..).obj _) = _
    rw [koszul_obj, panel_obj, Koszul.level_eq]
    congr 1
    ext ⟨⟩
    simp [pt]
  · exact resolved B (pt x) () hh

/-- Basepoint propagation for the univariate probe. No assumptions on
prices; the costs depend only on dimension. -/
lemma probe_bpf (n : ℕ) (A : DGCat.{0}) [Stable A] (P : Price A.triCat) (V) :
    Slot.Bpf (slot (C := (cat ℚ (one n) A).triCat) (eval ℚ (one n) A) P V)
      (bpfCost n) :=
  Bpf.slot_bpf _ n (fun _ => eval_exact ..) (probe_cubes n A)

end OAI.NumberTheory.Langlands.Probe
