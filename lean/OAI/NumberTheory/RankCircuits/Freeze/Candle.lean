module
public import OAI.NumberTheory.RankCircuits.Freeze.Bow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

def candle (z x : Z) : J.K :=
  J.read (E.T.psi (z-J.b.up) x / E.T.psi (-J.b.up) x)

def lamp (z : Z) (p : Pt) : J.K := J.candle z p.up

def gate (c : ℕ) (y : Z) (x : Grid J.d) : J.K :=
  J.lamp ((J.d/c) • y) (c • x.val)

theorem incl_candle {z x : Z} (hz : pr z ∈ J.full) (hx : pr x ∈ J.full) :
    J.incl (J.candle z x) = E.T.psi (z-J.b.up) x / E.T.psi (-J.b.up) x :=
  J.incl_read (J.S.div_mem
    (J.psi_mem (by rw [map_sub,pr_up]; exact J.full.sub_mem hz J.b_full) hx)
    (J.psi_mem (by rw [map_neg,pr_up]; exact J.full.neg_mem J.b_full) hx))

theorem lamp_pr (z x : Z) : J.lamp z (pr x) = J.candle z x := by
  unfold lamp candle
  let l := (pr x).up-x
  have hl : pr l = 0 := by simp [l]
  rw [show (pr x).up = l+x by simp [l], E.T.psi_period hl,E.T.psi_period hl,
    mul_div_mul_left _ _ (mult_ne _ _)]

theorem psi_guard {z x : Z} (hz : pr z ∈ J.main) (hx : pr x ∈ J.main) :
    E.T.psi (z-J.b.up) x ≠ 0 := by
  intro he
  rw [Theta.psi_eq_zero,map_sub,pr_up, ← add_sub_assoc,sub_eq_zero] at he
  exact J.b_not_main (he ▸ J.main.add_mem hx hz)

theorem psi_guard_zero {x : Z} (hx : pr x ∈ J.main) :
    E.T.psi (-J.b.up) x ≠ 0 := by
  simpa using J.psi_guard (z := 0) (by simp) hx

theorem candle_ne {z x : Z} (hz : pr z ∈ J.main) (hx : pr x ∈ J.main) :
    J.candle z x ≠ 0 := by
  apply (map_ne_zero J.incl).mp
  rw [J.incl_candle (J.main_full hz) (J.main_full hx)]
  exact div_ne_zero (J.psi_guard hz hx) (J.psi_guard_zero hx)

theorem candle_zero {x : Z} (hx : pr x ∈ J.main) :
    J.candle 0 x = 1 := by
  apply J.incl.injective
  rw [J.incl_candle (by simp) (J.main_full hx),zero_sub,div_self (J.psi_guard_zero hx),map_one]

theorem lamp_ne {z : Z} {p : Pt} (hz : pr z ∈ J.main) (hp : p ∈ J.main) :
    J.lamp z p ≠ 0 := J.candle_ne hz (by simpa)

theorem lamp_zero {p : Pt} (hp : p ∈ J.main) : J.lamp 0 p = 1 :=
  J.candle_zero (by simpa)

theorem grid_main (x : Grid J.d) : x.val ∈ J.main :=
  E.level_mono J.d_dvd (E.grid_level _ x.prop)

theorem gate_ne (c : ℕ) {y : Z} (hy : pr y ∈ J.main) (x : Grid J.d) :
    J.gate c y x ≠ 0 :=
  J.lamp_ne (by rw [map_nsmul]; exact J.main.nsmul_mem hy _)
    (J.main.nsmul_mem (J.grid_main x) _)

@[simp] theorem gate_zero (c : ℕ) (x : Grid J.d) : J.gate c 0 x = 1 := by
  rw [gate,smul_zero,J.lamp_zero (J.main.nsmul_mem (J.grid_main x) _)]

/-- Changing y by a d-torsion label at finest scale multiplies
by the corresponding Fourier character (and a constant scalar). -/
theorem gate_torsion {y : Z} (hy : pr y ∈ J.main)
    (t : Grid J.d) (w : Z) (hw : pr w = t.val) :
    ∃ a : J.K,
      J.incl a = mult (J.d • w) (J.d • y - J.b.up) ∧
      ∀ x, J.gate 1 (y+w) x = a * J.gate 1 y x * J.bow x t := by
  let l := J.d • w
  have hl : pr l = 0 := by unfold l; rw [map_nsmul,hw]; exact t.prop
  let z := J.d • y
  have hz : pr z ∈ J.full := by
    unfold z; rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _
  have e (x : Grid J.d) :
      J.incl (J.gate 1 (y+w) x) =
        mult l (z-J.b.up) * J.incl (J.gate 1 y x) * J.incl (J.bow x t) := by
    rw [gate,gate,Nat.div_one,one_smul,
      show J.d • (y+w) = l+z by rw [smul_add]; exact add_comm ..]
    have hx : pr x.val.up ∈ J.full := by rw [pr_up]; exact J.grid_full _
    unfold lamp
    rw [J.incl_candle (by rw [map_add,hl,zero_add]; exact hz) hx,J.incl_candle hz hx,
      add_sub_assoc,E.T.psi_period_left hl, incl_bow,Grid.chi_eq (pr_up x.val) hw]
    unfold l
    rw [phase.nsmul_left, pow_mul]
    ring
  let a := J.gate 1 (y+w) 0 / J.gate 1 y 0
  have val : J.incl a = mult l (z-J.b.up) := by
    unfold a
    rw [map_div₀,e,J.bow.zero_left,map_one,mul_one,
      mul_div_cancel_right₀ _ ((map_ne_zero J.incl).mpr (J.gate_ne _ hy _))]
  exact ⟨a,val,fun x => J.incl.injective (by rw [e,map_mul,map_mul,val])⟩

end OAI.NumberTheory.RankCircuits.EC.Job
