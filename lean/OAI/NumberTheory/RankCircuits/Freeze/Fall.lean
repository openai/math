module

public import OAI.NumberTheory.RankCircuits.Freeze.Flash
public import OAI.NumberTheory.RankCircuits.SPD.Double
public import OAI.NumberTheory.RankCircuits.SPD.Chamber

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD
open Real (exp)


variable (E : Env)

/-- Configuration to realize an endpoint. -/
structure Fall (d : ℕ) (x : Chamber (Port E)) where
  low : x.row.logH = -(d:ℝ)
  pilot : Pilot E
  arrive : arrive E pilot = std x.c
  rise : ∀ i, std (exp (-(d:ℝ)/2)) • view E pilot (lit E i) = lit E i

theorem Fall.fair {d x} (f : Fall E d x) : Fair E f.pilot :=
  fair_of_ns E (f.arrive.symm ▸ ns_std x.c)

private def target (d : ℕ) : SPD (Dot E) := (1 : SPD (Dot E)).scale d

private def zoom (d : ℕ) : GL (Dot E) ℝ := (diagE (fun _ => (d:ℝ)/2)).gl

private theorem zoom_target (d : ℕ) :
    target E d = (1 : SPD (Dot E)).pull (zoom E d) := by
  ext i j
  simp [target,zoom,mat_scale,mat_pull,mat_diagE,diagonal_apply,one_apply, ← Real.exp_add]

private theorem fall (d : ℕ) (x : Chamber (Port E))
    (h : x.row.logH = -(d:ℝ)) (hi : x.c.first = target E d) :
    Nonempty (Fall E d x) := by
  rw [zoom_target] at hi
  obtain ⟨g,ex,r⟩ := exists_frame_first hi
  refine ⟨h, ★(star g), ?_, ?_⟩
  · standardize; rw [star_star, ← ex]
  · standardize
    intro i
    have e : Pi.single (.inl i : Port E) 1 =
        Sum.elim (Pi.single i (1:ℝ) : Dot E → ℝ) 0 := by
      ext (j|j) <;> simp [Pi.single_apply]
    rw [val_star,transpose_transpose,e,r]
    ext (j|j)
    · simp [zoom,mat_diagE,Pi.single_apply, ← Real.exp_add, neg_div]
    · simp

theorem fall_chord (x : Chamber (Port E)) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ y z,
      Nonempty (Fall E d y) ∧ Nonempty (Fall E d z) ∧ y.chord z (1/2) = x := by
  obtain ⟨d,h⟩ := exists_nat_gt (max (dist 1 x.c.first) (-x.row.logH))
  obtain ⟨dc,dh⟩ := max_lt_iff.mp h
  have le : x.c.first ≤ target E d := by
    rw [le_iff_eval]
    intro t; rw [target,eval_scale]
    exact (eval_le 1 _ _).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr dc.le) (eval_nonneg ..))
  obtain ⟨c,e,pc,pe,m⟩ := exists_double (Function.Embedding.inl) le
  have dp : 0 < (d:ℝ) := dist_nonneg.trans_lt dc
  refine ⟨d, by exact_mod_cast dp, ?_⟩
  obtain ⟨z,w,s⟩ := exists_mid_hv x.row.logH x.row.logV x.row.theta
    (x.row.logH+d) (by linarith)
  rw [hv_coords,show x.row.logH-(x.row.logH+d) = -(d:ℝ) by ring] at s
  let a := hv (-(d:ℝ)) (x.row.logV+(x.row.logH+d))
  exact ⟨⟨a z,c⟩, ⟨a w,e⟩,
    fall E _ _ (logH_hv ..) pc, fall E _ _ (logH_hv ..) pe, Chamber.ext s m⟩


/-- Deterministic column retreat, for internal palette sampling. -/
@[internal] def drown (u : ℝˢ) (k : ℕˢ) (p : Pilot E) (Γ : Gamma E) : Gamma E :=
  opack fun i => retreat u (Γ i) (beacon E i) (hoist E k p)

theorem Fall.retreat {d : ℕ} (hd : 1 ≤ d) {x : Chamber (Port E)} (f : Fall E d x)
    {t u : ℝˢ} {Γ : Gamma E} (ready : Ready E t Γ)
    (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap)
    (h : u = t - std (d:ℝ)) (k : ℕˢ) :
    let Γ' := drown E u k f.pilot Γ
    Ready E u Γ' ∧ MostTiles (fun b =>
      ∀ i, Γ' i b = pullPole (sail E k f.pilot) (Γ i) b) := by
  have gap : u+1 ≤ t := by
    rw [h]; standardize
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  intro Γ'
  have e (i) : Γ' i = Freeze.retreat u (Γ i) (beacon E i) (hoist E k f.pilot) := by
    unfold Γ'; standardize; rfl
  have det := hoist_det E k f.pilot
  constructor
  case right =>
    refine (mostTiles_frameGood det).mono (fun b hb i => ?_)
    rw [e]; exact retreat_good _ _ _ _ _ hb
  intro i
  rw [e]
  apply (ready i).retreater ht hu gap (by rw [beacon_norm]; trop) det ((f.fair E).hoist k)
  have r : hexp ((u-t)/2) = std (exp (-(d:ℝ)/2)) := by
    rw [h]; standardize; congr 1; push_cast; ring
  rw [r, ← flash_lit E k, swing_flash, ← flash_smul,f.rise]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
