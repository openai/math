module

public import OAI.NumberTheory.RankCircuits.Spectral.Test
public import OAI.NumberTheory.RankCircuits.EC.Job

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env}

/-- Admissible shift label: full but avoids main. -/
def Fresh (J : Job E) (a : Z) : Prop := pr a ∈ J.full ∧ pr a ∉ J.main

/-- Four shifts; numerator roots disjoint from denominator roots.
Use period phase to reconcile any mismatch in the label sums on the
cover. -/
structure Weft (J : Job E) where
  (a b c d : Z)
  ha : Fresh J a
  hb : Fresh J b
  hc : Fresh J c
  hd : Fresh J d
  eqn : pr (a+b) = pr (c+d)
  disj₁ : pr a ≠ pr c
  disj₂ : pr a ≠ pr d

variable {J : Job E} {a : Z}

theorem grid_le_main (J : Job E) : grid J.d ≤ J.main :=
  (grid_mono J.d_dvd).trans (E.grid_level _)

theorem Fresh.nonzero (h : Fresh J a) (x : Grid J.d) :
    E.T.psi a x.up ≠ 0 := by
  intro hz
  apply h.2
  rw [eq_neg_of_add_eq_zero_right ((E.T.psi_eq_zero _ _).mp hz)]
  exact J.main.neg_mem (grid_le_main J x.up_mem)

theorem Fresh.add_right (h : Fresh J a) {z : Z} (hz : pr z ∈ J.main) :
    Fresh J (a+z) := by
  rw [Fresh, map_add]
  exact ⟨J.full.add_mem h.1 (J.main_full hz),
    mt (J.main.add_mem_cancel_right hz).mp h.2⟩

theorem Fresh.add_left (h : Fresh J a) {z : Z} (hz : pr z ∈ J.main) :
    Fresh J (z+a) := add_comm a z ▸ h.add_right hz

theorem fresh_multiple (J : Job E) (n : ℤ) (hn : n ≠ 0) (hn' : n.natAbs ≤ 100) :
    Fresh J (n • J.b.up) := by
  rw [Fresh, map_zsmul, pr_up]
  exact ⟨J.full.zsmul_mem J.b_full _, J.b_zsmul hn (hn'.trans <|
    J.d_large.trans <| Nat.le_self_pow (by decide) _)⟩

theorem Fresh.neg (h : Fresh J a) : Fresh J (-a) := by
  simpa [Fresh] using h

namespace Weft

variable (w : Weft J)

def gap : Z := w.a + w.b - (w.c + w.d)

lemma gap_period : pr w.gap = 0 := by rw [gap, map_sub, w.eqn, sub_self]

def pencil : Pencil E.T where
  label := w.a + w.b
  den x := E.T.psi w.a x * E.T.psi w.b x
  num x := E.T.psi w.c x * E.T.psi w.d x * phase w.gap x ^ 2
  den_sec := (E.T.sec_psi _).mul (E.T.sec_psi _)
  num_sec := ((E.T.sec_psi _).mul (E.T.sec_psi _)).relabel w.eqn
  cover x := by
    by_contra! h
    rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_left
      (pow_ne_zero _ (phase.ne_zero _ _))] at h
    simp only [E.T.psi_eq_zero] at h
    have eqn := w.eqn
    rw [map_add, map_add] at eqn
    rcases h with ⟨(ha|hb),(hc|hd)⟩
    · exact w.disj₁ (add_left_cancel (ha.trans hc.symm))
    · exact w.disj₂ (add_left_cancel (ha.trans hd.symm))
    · rw [add_left_cancel (hb.trans hc.symm), add_comm (pr w.c)] at eqn
      exact w.disj₂ (add_right_cancel eqn)
    · rw [add_left_cancel (hb.trans hd.symm)] at eqn
      exact w.disj₁ (add_right_cancel eqn)

lemma val_mem (x : Grid J.d) : w.pencil.val x ∈ J.S := by
  have hx := J.main_full (grid_le_main J x.up_mem)
  have hg : pr w.gap ∈ J.full := w.gap_period.symm ▸ J.full.zero_mem
  exact J.S.div_mem
    (J.S.mul_mem (J.S.mul_mem (J.psi_mem w.hc.1 hx) (J.psi_mem w.hd.1 hx))
      (J.S.pow_mem (J.phase_mem hg hx) _))
    (J.S.mul_mem (J.psi_mem w.ha.1 hx) (J.psi_mem w.hb.1 hx))

def test : Test J where
  toPencil := w.pencil
  read x := J.read (w.pencil.val x)
  read_ne x := by
    rw [← map_ne_zero J.incl, J.incl_read (w.val_mem x)]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (w.hc.nonzero x) (w.hd.nonzero x))
        (pow_ne_zero _ (phase.ne_zero _ _)))
      (mul_ne_zero (w.ha.nonzero x) (w.hb.nonzero x))
  agree x := (J.incl_read (w.val_mem x)).symm

lemma incl_read (x : Grid J.d) : J.incl (w.test.read x) =
    E.T.psi w.c x.up * E.T.psi w.d x.up * phase w.gap x.up ^ 2 /
      (E.T.psi w.a x.up * E.T.psi w.b x.up) :=
  (w.test.agree x).symm

end Weft

end OAI.NumberTheory.RankCircuits.Spectral
