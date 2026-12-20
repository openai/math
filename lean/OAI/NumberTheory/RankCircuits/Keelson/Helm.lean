module
public import OAI.NumberTheory.RankCircuits.SPD.HChamber
public import OAI.NumberTheory.RankCircuits.Keelson.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace SPD
open Matrix

local notation "B" => Fin 2

theorem pair_chart (p q : SPD B) :
    ∃ (g : GL B ℝ) (a b : B → ℝ), g.val.det = 1 ∧ p = flat g a ∧ q = flat g b ∧ a 1 = 0 := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_zero p q
  let d := g.val.det
  have hd : d ≠ 0 := GeneralLinearGroup.det_ne_zero g
  let m := diagonal ![d,1]
  have det : m.det = d := by simp [m,det_diagonal,Fin.prod_univ_two]
  let D : GL B ℝ := GeneralLinearGroup.mk'' m (by rw [det]; exact isUnit_iff_ne_zero.mpr hd)
  let a : B → ℝ := ![Real.log (d^2),0]
  have t (b : B → ℝ) : flat g b = flat (D⁻¹*g) (a+b) := by
    have e : diagE (a+b) = (diagE b).pull D := by
      apply SPD.ext
      rw [mat_diagE,mat_pull,mat_diagE]
      change _ = m.transpose * _ * m
      simp only [m,diagonal_transpose,diagonal_mul_diagonal]
      apply congrArg
      funext i
      fin_cases i <;> simp [-Real.log_pow,a,Real.exp_add,Real.exp_log (sq_pos_of_ne_zero hd)]
      ring
    rw [flat,flat,e,pull_pull,mul_inv_cancel_left]
  refine ⟨_,_,_,?_,t 0,t v, by simp [a]⟩
  have : D.val.det = d := det
  simp [this,d,GeneralLinearGroup.det_ne_zero]

end SPD

namespace Igneous.HighSeas
set_option linter.unusedSectionVars false
open NSA Growth ScaleSeq Crystal.Deck

variable {n : Type} [Fintype n] [DecidableEq n]

@[internal] def Chart (L : Turns) (x : HChamber n) (c : Clocks) : Prop :=
  hdet (hm L) = 1 ∧ ★(x.row = SPD.flat L ![c.1,c.2])

variable {L : Turns} {x y : HChamber n} {c d : Clocks}

theorem Chart.halfway (hx : Chart L x c) (hy : Chart L y d) :
    Chart L (x.chord y (1/2)) (halfway c d) := by
  standardize with hx hy
  refine ⟨hx.1,?_⟩
  change x.row.chord y.row _ = _
  rw [hx.2,hy.2,SPD.chord_flat]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

theorem Chart.separation (hx : Chart L x c) (hy : Chart L y d) :
    separation c d = hdist x.row y.row ^ 2 := by
  standardize with hx hy
  rw [SPD.dist_sq,hx.2,hy.2,SPD.dsq_flat,Fin.sum_univ_two]
  simp; ring

@[internal] def chartClocks (x : HChamber n) : Clocks := ipair x.panel.a x.panel.b

theorem Chart.fits (hx : Chart L x c) : Fits (via L) c 0 (chartClocks x) x.theta := by
  rw [fits_via]
  standardize with hx
  refine ⟨hx.1,?_⟩
  rw [SPD.hv_zero,← SPD.flat,← hx.2]
  exact x.row.hv_coords.symm

theorem exists_chart (hx : NS x) (hy : NS y) :
    ∃ L c d, Chart L x c ∧ Chart L y d ∧ Temperate c ∧ Temperate d := by
  obtain ⟨L,c,d,s,t,z⟩ : ∃ L c d, Chart L x c ∧ Chart L y d ∧ isnd c = 0 := by
    standardize
    obtain ⟨g,a,b,h,ex,ey,z⟩ := SPD.pair_chart x.row y.row
    have e (w : Fin 2 → ℝ) : ![w 0,w 1] = w := by ext i; fin_cases i <;> rfl
    exact ⟨g,(a 0,a 1),(b 0,b 1),⟨h,by rw [e,ex]⟩,⟨h,by rw [e,ey]⟩,z⟩
  have w : ifst c = hmap SPD.logdet x.row := by
    standardize with s z
    rw [s.2,SPD.logdet_flat,s.1]; simp [z,Fin.sum_univ_two]
  have one : ifst c ≼ 1 := w ▸ (hx.ch_row.map SPD.continuous_logdet).bounded
  have sep := s.separation t
  exact ⟨_,_,_,s,t,⟨one,by trop⟩,by
    unfold separation at sep
    constructor <;> trop [hx.ch_row.hdist hy.ch_row]⟩

theorem Temperate.halfway (hc : Temperate c) (hd : Temperate d) :
    Temperate (halfway c d) := by
  simp only [Temperate,HighSeas.halfway,ifst_ipair,isnd_ipair] at *
  constructor <;> trop

theorem dist_split :
    hdist x y ^ 2 = hdist x.row y.row ^ 2 + 1/2 * hdist x.c y.c ^ 2 := by
  standardize
  rw [Chamber.dist_sq,SPD.dist_sq,SPD.dist_sq]
  unfold Chamber.dsq
  ring

theorem mid_split (w : ℝˢ) :
    2 * (w * hdist x.c (x.chord y (1/2)).c ^ 2 + w * hdist (x.chord y (1/2)).c y.c ^ 2)
      = w * hdist x.c y.c ^ 2 := by
  standardize
  have h := SPD.dist_chord x.c y.c (1/2) 1
  rw [SPD.chord_one] at h
  simp only [Chamber.chord, Nat.cast_ofNat]
  rw [h, SPD.dist_chord_right, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
  ring

end Igneous.HighSeas
end OAI.NumberTheory.RankCircuits
