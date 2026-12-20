module

public import OAI.NumberTheory.ShaAV.SF.Edge.Cluster
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface

/- Modified from ShaFiniteness.Edge.Packing; see also credits in ShaFiniteness. -/

/-!
# Thermal packing applied to stars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Ops

namespace StarsV

private lemma allowance {p : Param} {g N B : ℝ} (hg : g ≤ p.P) (hN : N ≤ p.P ^ 105)
    (hB : 0 ≤ B) (hB' : B ≤ p.P ^ 2000) :
    δ p*B + (B/(2*θ p) + θ p*g) + (δ p*B + δ p*N) ≤ B/2 + p.P^2 := by
  have hd := δ_pos p
  have ht := θ_pos p
  have ht' : θ p ≤ 1 := by unfold θ; linarith
  have h : B/(2*θ p) ≤ B/2 + 2*δ p*B := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i : θ p * g ≤ p.P := (mul_le_mul_of_nonneg_left hg ht.le).trans
    (mul_le_of_le_one_left p.P_pos.le ht')
  have m := mul_le_mul_of_nonneg_left hN hd.le
  have b := mul_le_mul_of_nonneg_left hB' hd.le
  have : 4 * (δ p * p.P^2000) + δ p * p.P ^ 105 + p.P ≤ p.P^2 := by money only
  linarith

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

variable [Fintype Γ] [Nonempty Γ] [Fintype ι] [Nonempty ι]

lemma Cluster.witness {D : StarsV T p Γ ι} {B A X} (C : D.Cluster B A X)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Nat.card ι) ≤ p.P ^ 105) (hB : B ≤ p.P ^ 2000) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (B/2 + p.P ^ 2) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => C.cap (some i)), ?_⟩
  let y (v) := Finset.univ.sup' Finset.univ_nonempty (fun c => C.x v (some c))
  let g := log (Nat.card Γ)
  have h : Bnd (starV T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p) + θ p*g) :=
    Bnd.phi T (θ_pos p) (fun v => Bnd.union (C.diff v))
  have k : Bnd (T.phi y) J (δ p) (δ p*B + δ p*log (Nat.card ι)) :=
    Bnd.union (fun i => (C.upper (some i)).mono_left (T.law.mono fun v =>
      Finset.le_sup' (fun c => C.x v (some c)) (Finset.mem_univ (D.code v i))))
  have m := (((C.lower none).trans h).trans k).weaken (allowance hg hN C.nn hB)
  rw [show δ p + θ p + δ p = 1 by unfold θ; ring] at m
  simpa using m.moment.bound

/-- In a large priced star over cellwise stars indexed by a small alphabet,
find two very close endpoints. -/
theorem collision [Thermal.Packing.{1}] (D : StarsV T p Γ ι)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Fintype.card ι) ∈ Set.Icc (p.P ^ 95) (p.P ^ 105)) :
    ∃ i j : ι, i ≠ j ∧ dist (D.ray (some i)) (D.ray (some j)) ≤ 2 / p.P ^ 6 := by
  obtain ⟨η, hη, fresh⟩ := D.fresh
  let A (I : Set ℕ) := ⋃ j ∈ I, D.bits j
  have mono : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : D.bits j ⊆ A I := Set.subset_biUnion_of_mem hj
  have disj {I J} (h : Disjoint I J) : Disjoint (A I) (A J) := by
    simp only [A, Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => D.disj (h.ne_of_mem hi hj)
  let S : BlockSystem s.L := {
    total_eq := s.total_one
    lattice I := T.block.lattice (A I)
    mono := T.block.mono.comp mono
    indep h := T.block.indep (disj h)
  }
  let inp : Thermal.Input p ι s.L := {
    S := S
    probe := D.probe
    centered l := mesh_len p s.normalized _
    bounded := D.cap
    step l := mesh_simple p _
    radius := D.probe_radius
    copy j := s.meter.action (D.copy j)
    copy_on j l := (D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X := B ≤ p.P ^ 2000 ∧ Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta := η
    eta_pos := hη
    empty := ⟨pow_nonneg p.P_pos.le _, D.empty _⟩
    extend {B k X j a} h hj ha ha' h' := by
      obtain ⟨C⟩ := h.2
      obtain ⟨C'⟩ := fresh j ha ha'
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      exact ⟨h', C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := by
      obtain ⟨C⟩ := h.2
      exact ⟨C.nn, C.supp, C.cap, C.witness hg (by simpa using hN.2) h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := Thermal.Packing.collision inp hN
  change dist (D.probe _) (D.probe _) ≤ _ at h
  refine ⟨i,j,hij, (dist_triangle4 _ (D.probe (some i)) (D.probe (some j)) _).trans
    ((add_le_add (add_le_add (D.dist_probe _) h)
      ((dist_comm ..).trans_le (D.dist_probe _))).trans ?_)⟩
  suffices δ p + δ p ≤ 1 / p.P ^ 6 by linear_combination this
  money

end StarsV
end OAI.NumberTheory.ShaFiniteness.Edge
