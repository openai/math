module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send

/-!
# Station image costs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

variable (u : Setup)

theorem send_ht {A : u.d.R} (h : A.Good u.d.n) :
    u.params.ht (u.send A) ≤ₐ[2] std (A.cost u.d.n) := by
  obtain ⟨s,hs,a⟩ := h.supp
  have hn := OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S (n := u.d.n)
  have st := (Op.st_div_of_small hn (OAI.NumberTheory.ShaFiniteness.Fits.small (S := u.d.S))).add
    ((Op.st_std_div hn (Real.log ((s.ncard:ℝ)+1))).add h.hasSt)
  rw [←add_div, ←add_div, zero_add, zero_add] at st
  refine (show (_ : ℝˢ) ≤ₐ[2] _ from .of_le ?_).trans
    ((st.le (HasSt.of_std _)).mp le_rfl)
  refine div_le_div_of_nonneg_right ?_ (Op.cast_nonneg u.d.n)
  have ne := u.d.ne
  have f : HFinite u.d.S := inferInstance
  have g : HFinite u.h.I := inferInstance
  have b := A.bdd_logHouse
  have c := A.logHouse_nonneg
  standardize with ne f g b c a
  exact Represent.send_ht _ _ c b s hs a

@[internal] def Clears (x : Hy u.d.K) (A : u.params.mat) (b : ℝ) :=
  ★[n := u.d.n](Clear A x (b*(n:ℝ)))

theorem send_clear {A : u.d.R} (h : A.FiniteSupport)
    {x : Hy u.d.K} (hx : x ≠ 0) (g : (Op.scalar x : u.d.R).Good u.d.n)
    (k : (Op.scalar x * A).Good u.d.n)
    {b : ℝ} (bg : (Op.scalar x : u.d.R).cost u.d.n < b)
    (bk : (Op.scalar x * A).cost u.d.n < b) :
    u.Clears x (u.send A) b := by
  have pn := Op.cast_pos (OAI.NumberTheory.ShaFiniteness.Fits.large u.d.S (n := u.d.n))
  have l : (Op.scalar x : u.d.R).logHouse ≤ std b * (u.d.n : ℝˢ) :=
    (div_le_iff₀ pn).mp (by trop [(g.hasSt.lt (HasSt.of_std _)).mp bg])
  have m : NF.ht (u.send (Op.scalar x * A)) ≤ std b * (u.d.n : ℝˢ) := by
    rw [←div_le_iff₀ pn]
    change u.params.ht _ ≤ _
    have k' := ((HasSt.of_std _).lt (HasSt.of_std _)).mp bk
    trop [u.send_ht k]
  have eq := u.send_mul g.supp h
  rw [u.send_scalar] at eq
  have i := u.send_ok k.integral
  rw [eq] at m i
  have g1 := Op.integral_scalar_iff.mp g.integral
  have g2 := Op.bdd_scalar_iff.mp (Op.scalar x : u.d.R).bdd_logHouse
  have g3 := (Op.scalar x : u.d.R).logHouse_nonneg
  standardize with hx g1 g2 g3 i l m
  simp only [Matrix.smul_mul, Matrix.one_mul] at i m

  exact ⟨hx,g1,i,(house_le.mpr ⟨g3,g2⟩).trans l,m⟩

end OAI.NumberTheory.ShaFiniteness.Init.Setup
