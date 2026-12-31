module

public import OAI.NumberTheory.Langlands.NFlag.Quad
public import OAI.NumberTheory.Langlands.NFlag.Distance
public import OAI.NumberTheory.Langlands.NFlag.SbFlag
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Transport of pair statistics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

variable {n m : ℕ}

@[ext]
theorem ext {L : Type*} [PartialOrder L] [BoundedOrder L]
    {F G : NFlag n L} (h : ∀ i, F.ge i = G.ge i) : F = G := by
  cases F; cases G; congr; exact funext h

section
variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]

/-- A pair of flags has joint law a multiple of another pair's. -/
def PairScale (F : NFlag n L) (G : NFlag m L)
    (F' : NFlag n M) (G' : NFlag m M) (r : ℝ) : Prop :=
  ∀ i j, mass (F'.ge i ⊓ G'.ge j) = r * mass (F.ge i ⊓ G.ge j)

namespace PairScale
variable {F : NFlag n L} {G : NFlag m L} {F' : NFlag n M} {G' : NFlag m M} {r : ℝ}
  (h : PairScale F G F' G' r)
include h

theorem seq {K : Type*} [Lattice K] [BoundedOrder K] [Ranked K]
    {F'' : NFlag n K} {G'' : NFlag m K} {s : ℝ} (k : PairScale F' G' F'' G'' s) :
    PairScale F G F'' G'' (r * s) :=
  fun i j => by rw [k i j, h i j]; ring

theorem top : mass (⊤ : M) = r * mass (⊤ : L) := by simpa using h 0 0

theorem ge (i) : mass (F'.ge i) = r * mass (F.ge i) := by simpa using h i 0

theorem tr : F'.tr = r * F.tr := by simp [NFlag.tr, h.ge, Finset.mul_sum]

theorem cell (i j) : F'.cell G' i j = r * F.cell G i j := by
  unfold NFlag.cell
  rw [h i j, h _ j, h i _, h (i+1) _]; ring

theorem eval (f) : F'.eval G' f = r * F.eval G f := by
  simp [NFlag.eval, h.cell, mul_assoc, Finset.mul_sum]

theorem cost : F'.cost G' = r * F.cost G :=
  by rw [← eval_sq_sub, h.eval, eval_sq_sub]

omit h in
theorem d1 {G : NFlag n L} {G' : NFlag n M} (k : PairScale F G F' G' r) :
    F'.d1 G' = r * F.d1 G :=
  by rw [← eval_abs_sub, k.eval, eval_abs_sub]
end PairScale
end

open scoped Ac
variable {C D E : Ac} [Abel C] [Abel D] [Abel E] {X Y Z : C}
  (F : NFlag n (Sb X)) (G : NFlag m (Sb X))

theorem along_seq (e : IsoA X Y) (d : IsoA Y Z) :
    (F.along e).along d = F.along (e.trans d) := by ext; simp [Mor.seq_push]

theorem along_symm (e : IsoA X Y) :
    (F.along e).along e.symm = F := by ext; simp [← Mor.seq_push]

theorem along_transport (e : IsoA X Y) (A : AF C D) :
    (F.along e).transport A = (F.transport A).along (A.iso e) := by
  ext i : 1
  exact A.sub_push_of_monic e.hom_monic _

theorem transport_seq {A : AF C D} (h : A.Exact) (B : AF D E) :
    F.transport (A.seq B) = (F.transport A).transport B := by
  ext i : 1
  exact h.seq_sub B _

theorem transport_along {A B : AF C D} (e : AI A B) :
    (F.transport A).along (e.app X) = F.transport B := by
  ext i : 1
  exact e.push_sub _

variable [Measured C] [Measured D]

theorem mass_sb (S : Sb X) : mass S = (len C).sb S := by
  rw [mass, Sb.rk_bot, sub_zero, Sb.rk_eq]

@[simp] theorem mass_sb_top : mass (⊤ : Sb X) = len C X := by simp [mass, Sb.rk_bot]

theorem pairScale_transport {r : ℝ} {A : AF C D} (h : A.Scales r) :
    PairScale F G (F.transport A) (G.transport A) r := by
  intro i j
  rw [ge_transport, ge_transport, ← h.exact.sub_inf, mass_sb, h.sb_mul, mass_sb]

theorem pairScale_along (e : IsoA X Y) :
    PairScale F G (F.along e) (G.along e) 1 := by
  intro i j
  rw [ge_along, ge_along, ← e.hom_monic.push_inf, mass_sb,
      (len C).sb_push_monic e.hom_monic, one_mul, mass_sb]


/-- Root-mean-square discrepancy. -/
def rms : ℝ := F.d2 G / Real.sqrt (len C X)

theorem rms_nonneg : 0 ≤ F.rms G := div_nonneg (d2_nonneg ..) (Real.sqrt_nonneg _)

theorem rms_sq : F.rms G ^ 2 = F.cost G / len C X := by
  rw [rms, div_pow, d2_sq, Real.sq_sqrt ((len C).nonneg _)]

theorem rms_comm : F.rms G = G.rms F := by rw [rms, d2_comm, rms]

theorem rms_triangle {p : ℕ} (H : NFlag p (Sb X)) :
    F.rms H ≤ F.rms G + G.rms H := by
  unfold rms
  rw [← add_div]
  exact div_le_div_of_nonneg_right (d2_triangle ..) (Real.sqrt_nonneg _)

theorem rms_quad {p q : ℕ} (H : NFlag p (Sb X)) (J : NFlag q (Sb X)) :
    F.rms G ^ 2 + H.rms J ^ 2 ≤ F.rms H ^ 2 + F.rms J ^ 2 + G.rms H ^ 2 + G.rms J ^ 2 := by
  simp only [rms_sq, ← add_div]
  exact div_le_div_of_nonneg_right (quadrilateral ..) ((len C).nonneg _)

theorem PairScale.rms {F : NFlag n (Sb X)} {G : NFlag m (Sb X)}
    {U : D} {F' : NFlag n (Sb U)} {G' : NFlag m (Sb U)} {r : ℝ}
    (h : PairScale F G F' G' r) (hr : 0 < r) :
    F'.rms G' = F.rms G := by
  rw [← sq_eq_sq₀ (rms_nonneg ..) (rms_nonneg ..), rms_sq, rms_sq, h.cost,
      ← mass_sb_top, h.top, mass_sb_top, mul_div_mul_left _ _ hr.ne']

@[simp] theorem rms_along (e : IsoA X Y) :
    (F.along e).rms (G.along e) = F.rms G := (pairScale_along F G e).rms zero_lt_one

def disp (u : IsoA X X) : ℝ := F.rms (F.along u)

theorem disp_nonneg (u : IsoA X X) : 0 ≤ F.disp u := rms_nonneg ..

theorem disp_symm (u : IsoA X X) : F.disp u.symm = F.disp u := by
  rw [disp, disp, rms_comm, ← rms_along F (F.along u) u.symm, along_symm]

theorem disp_trans (u v : IsoA X X) : F.disp (u.trans v) ≤ F.disp u + F.disp v := by
  refine (F.rms_triangle (F.along v) _).trans_eq ?_
  rw [← along_seq, rms_along, add_comm]
  rfl

/-- Quadrilateral for commuting involutions. -/
theorem disp_quad (u v : IsoA X X) (hu : u.symm = u)
    (c : u.trans v = v.trans u) :
    F.disp (u.trans v)^2 ≤ F.disp u^2 + F.disp v^2 := by
  have h := F.rms_quad (F.along (u.trans v)) (F.along u) (F.along v)
  have e : (F.along u).rms (F.along v) = F.disp (u.trans v) := by
    rw [← rms_along _ _ u.symm, along_symm, hu, along_seq, ← c, disp]
  rw [e, ← along_seq, rms_along, rms_comm _ F,
      along_seq, c, ← along_seq, rms_along, rms_comm (F.along v) F,
      along_seq, ← c] at h
  unfold disp at *
  linarith only [h]


theorem disp_transport {r : ℝ} {A : AF C D} (h : A.Scales r) (hr : 0 < r)
    (u : IsoA X X) :
    (F.transport A).disp (A.iso u) = F.disp u := by
  rw [disp, ← along_transport]
  exact (F.pairScale_transport _ h).rms hr

theorem disp_along (e : IsoA X Y) (u : IsoA X X) (v : IsoA Y Y)
    (h : u.trans e = e.trans v) :
    (F.along e).disp v = F.disp u := by
  rw [disp, along_seq, ← h, ← along_seq, rms_along, disp]

theorem rms_le (G : NFlag n (Sb X)) (k : ℕ)
    (h : ∀ j, F.ge (j+k) ≤ G.ge j)
    (h' : ∀ i, G.ge (i+k) ≤ F.ge i) :
    F.rms G ≤ k := by
  by_cases hz : Real.sqrt (len C X) = 0
  · simp [rms, hz]
  rw [rms, div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)), mul_comm, ← mass_sb_top]
  exact F.d2_le G k h h'

theorem disp_le (u : IsoA X X) (k : ℕ)
    (h : Loss u.hom F F k) (h' : Loss u.inv F F k) :
    F.disp u ≤ k := by
  apply F.rms_le
  · intro j
    simpa [← Mor.seq_push] using u.hom.push_mono (Mor.sends_iff_push.mp (h' j))
  · intro i
    exact Mor.sends_iff_push.mp (h i)

end OAI.NumberTheory.Langlands.NFlag

