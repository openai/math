module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.HeightClosure
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import OAI.NumberTheory.Transcendence.Curves.SolMaps

/-! # Managed radii for ordinary disks; section bounds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

variable {v : Place} {S : Type*} {s : S → ℂ × Place}
variable {L : Line ℚ} {A : Cover L}

/-- Reciprocal control via managing a divided difference. -/
private lemma margin {x y : ℂ} {r : ℝ} (h : exp (-r) ≤ v.abv x)
    (hd : v.abv (x-y) < exp (-(v.a+r))) :
    exp (-(v.a+r)) ≤ v.abv y := by
  by_contra! k
  cases v with
  | arch σ =>
    have le := (Place.arch σ).abv.add_le (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_arch] at hd k
    refine (not_lt_of_ge (h.trans le)) ((add_lt_add hd k).trans_le ?_)
    rw [← mul_two, show -r = -(1+r)+1 by ring, exp_add _ 1]
    gcongr; linarith [add_one_le_exp 1]
  | fin w =>
    have le := w.nonarch (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_fin, zero_add] at hd k
    exact (not_lt_of_ge (h.trans le)) (max_lt hd k)

abbrev pe (L : Line ℚ) (z : ℂ) := L.d.eval₂ (algebraMap ℚ ℂ) z

lemma Managed.near {y : S → ℂ} (h : ∀ i, (s i).2.abv (y i - (s i).1) ≤ 1) :
    Managed s y := by
  simpa using (Managed.small h).add Managed.center

structure Radius (L : Line ℚ) (r : ℂ → Place → ℝ) : Prop extends Fund r where
  lower {t : ℂ} {v : Place} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) :
      exp (-r t v) ≤ v.abv (pe L y)

private structure Near where
  t : ℂ
  v : Place
  y : ℂ
  near : v.abv (y-t) ≤ 1

lemma radius (L : Line ℚ) : ∃ r, Radius L r := by
  have h : Managed (fun i : Near => (i.t,i.v)) Near.y := Managed.near Near.near
  obtain ⟨z,⟨c,hc,k⟩,e⟩ := Managed.center.diff_geo h L.d
  have hinv : Managed.Full (fun t => (pe L t)⁻¹) :=
    Managed.full_inv (z := pe L) (Managed.center.eval _)
  obtain ⟨b,hb,h⟩ := hinv
  refine ⟨_, (Fund.a.add hb).add hc, ?_⟩
  intro t v ht y hy
  let i : Near := ⟨t,v,y,hy.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (((Fund.a.add hb).add hc).nonneg t v)))⟩
  have t0 : exp (-b t v) ≤ v.abv (pe L t) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos_iff.mpr ht), ← map_inv₀]
    exact h (t,v)
  have diff : pe L t - pe L y = (t-y)*z i := e i
  refine le_trans ?_ (margin t0 ?_)
  · rw [exp_le_exp]; linarith [hc.nonneg t v]
  · rw [diff, map_mul, show t-y = -(y-t) by ring, AbsoluteValue.map_neg]
    calc
      _ ≤ v.abv (y-t) * exp (c t v) :=
        mul_le_mul_of_nonneg_left (k i) (AbsoluteValue.nonneg ..)
      _ < exp (-(v.a+b t v+c t v)) * exp (c t v) :=
        mul_lt_mul_of_pos_right hy (exp_pos _)
      _ = _ := by rw [← exp_add]; ring_nf

namespace Radius
variable {r : ℂ → Place → ℝ} (h : Radius L r)
include h

lemma ordinary {t : ℂ} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) : pe L y ≠ 0 :=
  v.abv.pos_iff.mp ((exp_pos _).trans_le (h.lower ht hy))

lemma line (p : S → Sol (algebraMap ℚ ℂ) L.R) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (p i L.t - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : L.R) :
    Managed s (fun i => p i a) := by
  have hm : Managed s (fun i => p i L.t) :=
    Managed.near (fun i => (hp i).le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg ..))))
  have inv : Managed s (fun i => (pe L (p i L.t))⁻¹) := by
    refine ⟨r,h.toFund,fun i => ?_⟩
    have l := h.lower (ht i) (hp i)
    dsimp only
    rw [map_inv₀, inv_le_comm₀ ((exp_pos _).trans_le l) (exp_pos _), ← exp_neg]
    exact l
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj L.d a
  have eq i : p i a = b.eval₂ (algebraMap ℚ ℂ) (p i L.t) * ((pe L (p i L.t))⁻¹)^n := by
    rw [pe, ← L.sol_poly, ← L.sol_poly, ← e, map_mul, map_pow, inv_pow]
    exact (mul_inv_cancel_right₀ (pow_ne_zero n
      ((L.d_unit.map (p i)).ne_zero)) _).symm
  rw [funext eq]
  exact (hm.eval b).mul (inv.pow n)

lemma sheetValue (p : S → A.Pt (algebraMap ℚ ℂ)) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (A.z (p i) - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : A) :
    Managed s (fun i => p i a) := by
  obtain ⟨P,hP,e⟩ := Algebra.IsIntegral.isIntegral (R := L.R) a
  exact Managed.roots (fun i => ((p i).restrict L.R).toRingHom)
    (h.line (fun i => (p i).restrict L.R) ht hp) hP
    (fun i => Sol.isRoot_restrict e (p i))

end Radius

private structure Sample (A : Cover L) (r : ℂ → Place → ℝ) where
  t : ℂ
  v : Place
  p : A.Pt (algebraMap ℚ ℂ)
  good : pe L t ≠ 0
  near : v.abv (A.z p - t) < exp (-r t v)

lemma Radius.uniform {r} (h : Radius L r) {ι : Type*} [Fintype ι] (a : ι → A) :
    ∃ b, Fund b ∧ ∀ (t) (v : Place) (p : A.Pt (algebraMap ℚ ℂ)), pe L t ≠ 0 →
      v.abv (A.z p - t) < exp (-r t v) → ∀ i, v.abv (p (a i)) ≤ exp (b t v) := by
  have f := h.sheetValue (s := fun x : Sample A r => (x.t,x.v)) Sample.p Sample.good Sample.near
  obtain ⟨b,hb,k⟩ := Managed.all _ (fun i => f (a i)) Finset.univ
  exact ⟨b,hb,fun t v p ht hp i => k i (Finset.mem_univ _) ⟨t,v,p,ht,hp⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
