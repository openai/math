module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Dust.Pivot

/-! Exact meromorphic pivoting -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} {X Y Z : Slip F.K}

namespace Dust
variable (d : Dust F)

open Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]

private lemma scale (B : Matrix ι ι (Q X).WB) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ M : Matrix ι ι (Q X).W,
      WB.of.mapMatrix M = WB.of (d.r X ^ n) • B := by
  have entry (i j : ι) :
      ∀ᶠ n : ℕ in Filter.atTop, ∃ a, WB.of a = WB.of (d.r X ^ n) * B i j := by
    have h : Filter.Tendsto (fun n : ℕ => ‖WB.of (d.r X)‖ ^ n * ‖B i j‖)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (d.norm_r X)).mul_const ‖B i j‖
    filter_upwards [h.eventually_le_const zero_lt_one] with n hn
    rw [← WB.norm_le_one_iff,map_pow]
    exact (norm_mul_le ..).trans (le_trans (by gcongr; exact norm_pow_le ..) hn)
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (entry i))]
    with n hn
  choose m hm using hn
  exact ⟨.of m,Matrix.ext hm⟩

private lemma correction_unit (B M : Matrix ι ι (Q X).W) (h : det B = 1) :
    IsUnit (B - d.r X • M) := by
  let J : Ideal (Q X).W := Ideal.jacobson ⊥
  let f := Ideal.Quotient.mk J
  have m : f.mapMatrix (d.r X • M) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (d.jac X))
  have hj : det (B - d.r X • M) - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,RingHom.map_det,map_sub,m,
      sub_zero,← RingHom.map_det,h,map_one,sub_self]
  rw [isUnit_iff_isUnit_det]
  simpa using Ideal.mem_jacobson_bot.mp hj 1

private lemma correct (M N : Matrix ι ι (Q X).W) (n : ℕ)
    (hm : N * M = d.r X ^ n • 1) (P : ι → Prop)
    (B : Matrix ι ι (Q X).W) (hb : det B = 1)
    (hc : ∀ i, P i → ∀ j, ¬P j → (B*M) i j ∈ d.dust X (n+1)) :
    ∃ C : (Matrix ι ι (Q X).W)ˣ, ∀ i, P i → ∀ j, ¬P j →
      d.t0 X ∣ (C.val * M) i j := by
  have entry (i j : ι) :
      ∃ e, P i → ¬P j → d.t0 X ∣ (B*M) i j - d.r X * (d.r X ^ n * e) := by
    by_cases h : P i ∧ ¬P j
    · obtain ⟨a,b,eq⟩ := d.mem_dust.mp (hc i h.1 j h.2)
      exact ⟨b,fun _ _ => ⟨a,by rw [← eq]; ring⟩⟩
    · exact ⟨0, fun hi hj => False.elim (h ⟨hi,hj⟩)⟩
  choose e he using entry
  refine ⟨(d.correction_unit B (of e * N) hb).unit, fun i hi j hj => ?_⟩
  rw [IsUnit.unit_spec,sub_mul,smul_mul_assoc,mul_assoc,hm,mul_smul_comm,mul_one]
  exact he i j hi hj

private lemma map_smul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a : A) (M : Matrix ι ι A) :
    f.mapMatrix (a • M) = f a • f.mapMatrix M :=
  Matrix.ext fun _ _ => map_mul f _ _

lemma merPivot (b : (Matrix ι ι (Q X).WB)ˣ) (P : ι → Prop) :
    X.Locally fun Y f =>
      ∃ C : (Matrix ι ι (Q Y).W)ˣ, ∀ i, P i → ∀ j, ¬P j →
        WB.of (d.t0 Y) ∣ (WB.of.mapMatrix C.val * (res f).wb.mapMatrix b.val) i j := by
  obtain ⟨n,⟨M,hM⟩,N,hN⟩ := ((d.scale b.val).and (d.scale b⁻¹.val)).exists
  have hm : N * M = d.r X ^ (n+n) • 1 := by
    suffices WB.of.mapMatrix (N*M) = WB.of.mapMatrix (d.r X ^ (n+n) • 1) from
      Matrix.ext fun i j => WB.of_injective (Matrix.ext_iff.mpr this i j)
    rw [map_mul,hM,hN,smul_mul_assoc,mul_smul_comm,Units.inv_mul,
      map_smul,pow_add,map_mul,map_one,smul_smul]
  refine (d.pivot (n+n+1) M P).mono ?_
  rintro Y f ⟨B,hB,hc⟩
  obtain ⟨C,hC⟩ := d.correct ((res f).w.mapMatrix M) ((res f).w.mapMatrix N)
    (n+n) (by rw [← map_mul,hm,map_smul,map_pow,map_one,d.r_map]) P B hB hc
  have he : WB.of.mapMatrix ((res f).w.mapMatrix M) =
      WB.of (d.r Y ^ n) • (res f).wb.mapMatrix b.val := by
    rw [show WB.of.mapMatrix ((res f).w.mapMatrix M) = (res f).wb.mapMatrix (WB.of.mapMatrix M)
      from Matrix.ext fun _ _ => (Osc.Hom.wb_of ..).symm]
    rw [hM,map_smul,(res f).wb_of,map_pow (res f).w,d.r_map]
  refine ⟨C,fun i hi j hj => ?_⟩
  have h : WB.of (d.t0 Y) ∣
      WB.of.mapMatrix (C.val * (res f).w.mapMatrix M) i j :=
    map_dvd WB.of (hC i hi j hj)
  rw [map_mul,he,mul_smul_comm,map_pow] at h
  exact ((d.unit_r Y).pow n).dvd_mul_left.mp h
