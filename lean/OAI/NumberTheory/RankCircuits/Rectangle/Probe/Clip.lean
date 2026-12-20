module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Active

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

open Real
variable {p : Nat.Primes}

namespace Mesh
variable (g : Mesh p)

private lemma cutpoints (I : Band) : ∃ a b : ℤ,
    (∀ z, (g.atom z).Inside I ↔ z ∈ Finset.Ico a b) ∧
    I.a < g.pt a ∧ g.pt b < I.b ∧ g.pt (a-1) ≤ I.a ∧ I.b ≤ g.pt (b+1) := by
  let a := ⌊log I.a / g.δ⌋ + 1
  let b := ⌈log I.b / g.δ⌉ - 1
  have L (z) : I.a < g.pt z ↔ a ≤ z := by
    rw [← log_lt_log_iff I.pos (g.pt_pos _), g.log_pt, ← div_lt_iff₀ g.δ_pos,
      ← Int.floor_lt]
    omega
  have R (z) : g.pt z < I.b ↔ z ≤ b := by
    rw [← log_lt_log_iff (g.pt_pos _) I.pos', g.log_pt, ← lt_div_iff₀ g.δ_pos,
      ← Int.lt_ceil]
    omega
  refine ⟨a,b, fun z => ?_, (L _).mpr le_rfl, (R _).mpr le_rfl, ?_, ?_⟩
  · change (I.a < g.pt z ∧ g.pt (z+1) < I.b) ↔ _
    rw [L,R,Finset.mem_Ico]; omega
  · rw [← not_lt,L]; omega
  · rw [← not_lt,R]; omega


private lemma telescopes (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ z ∈ Finset.Ico a b, (f (z+1) - f z) = f b - f a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b h ih =>
    rw [← Order.succ_eq_add_one, ← Finset.insert_Ico_right_eq_Ico_succ h,
      Finset.sum_insert (by simp), ih, Order.succ_eq_add_one]; ring

lemma clip {I} (s : Slim p I) (f : ℝ → ℝ) {e : ℝ}
    (mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → f a ≤ f b)
    (rate : ∀ z, I.a ≤ g.pt (z+1) → f (g.pt (z+1)) - f (g.pt z) ≤ e)
    (cost : g.Tile → ℝ)
    (eq : ∀ i ∈ g.active I, cost i =
      f (g.layer i (g.lap I i)).b - f (g.layer i (g.lap I i)).a) :
    f I.b - f I.a - ∑ i ∈ g.active I, cost i ∈ Set.Icc 0 (2*e) := by
  obtain ⟨a,b,iff,l,r,k,m⟩ := g.cutpoints I
  have sum : ∑ i ∈ g.active I, cost i =
      ∑ z ∈ Finset.Ico a b, (f (g.pt (z+1)) - f (g.pt z)) := by
    apply Finset.sum_bij (fun i _ => g.code i (g.lap I i))
    · intro i hi
      rw [← iff,g.atom_code]; exact lap_at hi
    · intro i _ i' _ h
      have t := congrArg (· % (g.N : ℤ)) h
      simp only [g.code_mod] at t
      exact Fin.ext (by exact_mod_cast t)
    · intro z hz
      obtain ⟨i,j,rfl⟩ := g.decode z
      rw [← iff,g.atom_code] at hz
      have h : g.At I i j := hz
      exact ⟨i,h.active,by rw [h.lap s]⟩
    · intro i hi; rw [eq i hi, ← g.atom_code]; rfl
  have upper : f I.b - f I.a - (f (g.pt b) - f (g.pt a)) ≤ 2*e := by
    have A := rate (a-1) (by simpa using l.le)
    rw [sub_add_cancel] at A
    linarith only [A,rate b (I.lt.le.trans m),mono (g.pt_pos _) k, mono I.pos' m]
  rw [sum]
  rcases le_total a b with h|h
  · rw [telescopes (fun z => f (g.pt z)) h]
    exact ⟨sub_nonneg.mpr (sub_le_sub (mono (g.pt_pos _) r.le) (mono I.pos l.le)), upper⟩
  · rw [Finset.Ico_eq_empty (not_lt.mpr h), Finset.sum_empty, sub_zero]
    exact ⟨sub_nonneg.mpr (mono I.pos I.lt.le), by
        linarith only [upper,mono (g.pt_pos _) (g.pt_strict.monotone h)]⟩


lemma clip_ell {I} (s : Slim p I) :
    I.ell - ∑ i ∈ g.active I, (g.cell i).ell ∈ Set.Icc 0 (2*g.δ) := by
  rw [I.ell_eq]
  refine g.clip s log log_le_log ?_ _ ?_
  · intro z _
    simp [g.log_pt,add_mul]
  · intro i _
    rw [← Band.ell_eq, layer, Band.ell_scale _ (rho_pos ..)]

lemma atom_weight (z) : (g.atom z).b * (g.atom z).mu = g.err := by
  rw [Band.mu, mul_sub, mul_inv_cancel₀ (g.atom z).pos'.ne']
  simp only [atom,err]
  rw [g.pt_next, mul_assoc, mul_inv_cancel₀ (g.pt_pos _).ne', mul_one]

lemma clip_mu {I} (s : Slim p I) :
    I.mu - ∑ i ∈ g.active I, (g.cell i).mu / rho p (g.lap I i) ∈
      Set.Icc 0 (2*(g.err/I.a)) := by
  rw [Band.mu, ← neg_sub_neg I.b⁻¹ I.a⁻¹]
  refine g.clip s (fun r => -r⁻¹) (fun a h => neg_le_neg (inv_anti₀ a h)) ?_ _ ?_
  · intro z hz
    rw [neg_sub_neg, le_div_iff₀ I.pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hz (g.atom z).mu_pos.le).trans (g.atom_weight z).le
  · intro i _
    rw [neg_sub_neg, ← Band.mu, layer, Band.mu_scale _ (rho_pos ..)]


lemma cell_ell (i) : (g.cell i).ell = g.δ := g.atom_ell _

lemma cell_lower (i) : (g.cell i).a * (g.cell i).mu ≤ (g.cell i).ell := by
  let c := g.cell i
  change c.a * c.mu ≤ log (c.b/c.a)
  rw [Band.mu, mul_sub, mul_inv_cancel₀ c.pos.ne', ← div_eq_mul_inv]
  simpa using one_sub_inv_le_log_of_pos (div_pos c.pos' c.pos)

lemma cell_upper (i) : (g.cell i).ell ≤ (g.cell i).b * (g.cell i).mu :=
  (g.cell_ell i).le.trans (g.δ_err.trans (g.atom_weight _).ge)

lemma cell_over (i) : (g.cell i).b * (g.cell i).mu ≤ (1+g.err) * (g.cell i).ell := by
  rw [g.cell_step, mul_assoc, err, add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (g.cell_lower _) g.step_pos.le

lemma shell_ell : ∑ i, (g.cell i).ell = ell p := by
  simp_rw [g.cell_ell]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,mul_comm,g.δ_all]

lemma shell_mu : ∑ i, (g.cell i).mu ≤ 1 := by
  let f (n : ℕ) := (g.pt n)⁻¹
  calc
    _ = ∑ i : Fin g.N, (f i - f (i.val+1)) := by simp [cell,Band.mu,atom,f,Tile]
    _ = f 0 - f g.N := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)), Finset.sum_range_sub' f]
    _ ≤ _ := by simpa [f,g.pt_zero] using sub_le_self (1:ℝ) (inv_nonneg.mpr (g.pt_pos g.N).le)

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
