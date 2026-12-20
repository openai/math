module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Sway
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Volume

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open Amp (fluct fluct_nonneg point)
open scoped Pointwise

private lemma shear {F : Type} [NormedField F] (h : GL2 F) (a x : F) :
    fluct (h⁻¹ * upper (a*x) * h) = ‖a‖ * fluct (h⁻¹ * upper x * h) := by
  let q t := h⁻¹ * upper t * h
  have z : q 0 = 1 := by simp [q]
  have entry :
      (q (a*x)).a - 1 = a * ((q x).a - 1) ∧
      (q (a*x)).b = a * (q x).b ∧
      (q (a*x)).c = a * (q x).c ∧
      (q (a*x)).d - 1 = a * ((q x).d - 1) := by
    have e :
        (q (a*x)).a - (q 0).a = a * ((q x).a - (q 0).a) ∧
        (q (a*x)).b - (q 0).b = a * ((q x).b - (q 0).b) ∧
        (q (a*x)).c - (q 0).c = a * ((q x).c - (q 0).c) ∧
        (q (a*x)).d - (q 0).d = a * ((q x).d - (q 0).d) := by
      dsimp only [q]
      simp only [GL2.mul_a, GL2.mul_b, GL2.mul_c, GL2.mul_d, upper_a, upper_b,
        upper_c, upper_d, mul_one, mul_zero, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    simpa [z] using e
  change fluct (q _) = ‖a‖ * fluct (q _)
  simp only [fluct, entry.1, entry.2.1, entry.2.2.1, entry.2.2.2, norm_mul, mul_add]

variable {D : Amp (GL2 (Ade K))}

/-- The right shift corresponding to a left upper shift. -/
private def slip (b : Ade K) (c : G) (t : Ade K) := c⁻¹ * upper (b*t) * c

private lemma slip_scale (s : ℝ) (v : Spot K none) (c : G) (t : Ade K) (n : ℕ) :
    fluct (v.place.readG (slip (Ade.dial K s ^ n)⁻¹.val c t)) =
      (Real.exp s)⁻¹ ^ n * fluct (v.place.readG (slip 1 c t)) := by
  unfold slip
  rw [one_mul]
  -- map down
  simp only [map_mul, map_inv, Place.readG, map_upper]
  rw [shear, rear_dial]
  have eqn : ‖v.place.read (Ade.dial K (-(n*s))).val‖ = (Real.exp s)⁻¹ ^ n := by
    change ‖v.read ((Ade.dial K _).val none)‖ = _
    rw [dial_none]
    erw [v.read_algebraMap, norm_algebraMap, norm_one, mul_one]
    change ‖Real.exp _‖ = _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      Real.exp_nat_mul, inv_pow]
  rw [eqn]

/-- Translate upper parameters by principal adeles to put them in
a compact set, small enough on the finite side uniformly in the window. -/
private lemma adjust (l : Ade.leftLevel K D) {C : Set G} (hC : IsCompact C) :
    ∃ T : Set (Ade K), IsCompact T ∧
      ∀ t, ∃ a, Ade.diag a + t ∈ T ∧
        ∀ b ∈ Ade.box K, ∀ c ∈ C, Quiet D (slip b c (Ade.diag a + t)) := by
  have near : ∀ᶠ t in 𝓝 (0 : Ade K),
      ∀ bc ∈ Ade.box K ×ˢ C, Quiet D (slip bc.1 bc.2 t) := by
    apply (Ade.box_compact.prod hC).eventually_forall_of_forall_eventually
    intro bc _
    have h := (show Continuous (fun z : _ × _ => slip z.2.1 z.2.2 z.1) by
      unfold slip; fun_prop).tendsto (0,bc)
    rw [show slip bc.1 bc.2 0 = 1 by simp [slip]] at h
    exact h.eventually (quiet_near l)

  -- Uniformly on a neighborhood of t: approximate -t by
  -- a principal adele, allowing an error supported at infinity too.
  have around (t : Ade K) :
      ∃ a, ∀ᶠ y in 𝓝 t,
        ∀ b ∈ Ade.box K, ∀ c ∈ C, Quiet D (slip b c (Ade.diag a + y)) := by
    have h := (continuous_add.tendsto (-t,t))
    rw [neg_add_cancel, nhds_prod_eq] at h
    obtain ⟨⟨a,d⟩, ha⟩ := (Ade.strong K).mem_nhds (h.eventually near).curry
    refine ⟨a,ha.mono (fun y hy b hb c hc => ?_)⟩
    have e : cold (slip b c (Ade.diag a + y)) =
        cold (slip b c (Ade.diag a + Ade.send none d + y)) := cold_congr (by
      intro p
      simp [slip, Ade.send_apply_of_ne])
    rw [Quiet, e]
    exact hy (b,c) ⟨hb,hc⟩

  -- Compactness allows finitely many principal adjustments on representatives.
  obtain ⟨B,hB,rep⟩ := Ade.cocompact K
  choose a ha using around
  obtain ⟨F,-,hF⟩ := hB.elim_nhds_subcover _ (fun t _ => ha t)
  let S := (fun t => Ade.diag (a t)) '' (F : Set (Ade K))
  refine ⟨S+B, (F.finite_toSet.image _).isCompact.add hB, fun t => ?_⟩
  obtain ⟨u,hu⟩ := rep t
  rw [add_comm] at hu
  obtain ⟨x,hx,q⟩ := Set.mem_iUnion₂.mp (hF hu)
  refine ⟨a x + u, ?_⟩
  rw [map_add, add_assoc]
  exact ⟨Set.add_mem_add ⟨x,hx,rfl⟩ hu,q⟩

/-- Up to the wall, any left upper shift on a tower window is
a right shift costing exponentially little when applied to the deck. -/
lemma DeckReady.sliding (d : DeckReady s D) {C : Set G} (hC : IsCompact C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ L, IsCompact L ∧
      ∀ n, ∀ c ∈ C, ∀ t, ∃ g γ,
        rung K s n * c * g = wall K s γ * (upper t * (rung K s n * c)) ∧
        (point g * D - D).Bound (R * (Real.exp s)⁻¹ ^ n) L := by
  obtain ⟨T,hT,rep⟩ := adjust d.level hC
  let S := (fun z => slip z.1 z.2.1 z.2.2) ''
    (Ade.box K ×ˢ (C ×ˢ T))
  have hS : IsCompact S :=
    (Ade.box_compact.prod (hC.prod hT)).image (by unfold slip; fun_prop)
  obtain ⟨M,m,L,hL,envelope⟩ := sway d.rough hS

  let f (v : Spot K none) (g : G) := fluct (v.place.readG g)
  have cf : Continuous (fun g => ∑ v, f v g) := continuous_finsetSum _
    (fun v _ => continuous_fluct.comp v.place.continuous_readG)
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn cf.continuousOn
  have one v g (hg : g ∈ S) : f v g ≤ max b 0 :=
    (Finset.single_le_sum (f := fun v => f v g) (fun _ _ => fluct_nonneg _)
      (Finset.mem_univ v)).trans ((le_abs_self _).trans ((hb _ hg).trans (le_max_left ..)))

  refine ⟨M * max b 0, by positivity, L,hL, fun n c hc t => ?_⟩
  obtain ⟨a,ha,q⟩ := rep t
  let u := Ade.diag a + t
  have mem z (hz : z ∈ Ade.box K) : slip z c u ∈ S :=
    ⟨(z,c,u), ⟨hz,hc,ha⟩, rfl⟩
  have hn := rear_box_one K d.pos n
  refine ⟨slip (Ade.dial K s ^ n)⁻¹.val c u, (upper a, 1), ?_, ?_⟩
  · rw [wall_main, map_upper, ← mul_assoc _ (upper t), ← upper_add,
      ← mul_assoc _ (rung K s n), rung, through]
    unfold slip u
    group
  · rw [mul_assoc, mul_comm (max _ _)]
    refine envelope _ (mem _ hn) (q _ hn c hc) _ (fun v => ?_)
    rw [slip_scale]
    have h1 : 1 ∈ Ade.box K := by simpa using rear_box_one K d.pos 0
    exact mul_le_mul_of_nonneg_left (one v _ (mem _ h1)) (by positivity)

end OAI.NumberTheory.RankCircuits.LT.Kernel
