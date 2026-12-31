module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather.CoilGuard
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Throb
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer.Good.MixerOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Recode
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Capped.CapSq

/-!
# Full pulse by scrambling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}
namespace Weather
variable {m k : ℕ}

private lemma skew_inj (p : Azimuth m) {a b : Twin m} (h : a.2 = b.2)
    (e : skewTo p.step a = skewTo p.step b) : a = b := by
  simp only [skewTo,skew,zpow_sub,zpow_natCast,h,← div_eq_mul_inv,div_left_inj] at e
  have e' := congrArg (fun x => (p.index x).val) e
  simp only [p.index_step, Nat.mod_eq_of_lt (Fin.isLt _)] at e'
  exact Prod.ext (Fin.ext e') h

private def jumble (p : Azimuth m) :
    Twin m × Loop m ≃ Fin (2^m) × Loop m × Loop m :=
  Equiv.ofBijective (fun z => (z.1.2,z.2,z.2*(skewTo p.step z.1)⁻¹)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨a,u⟩ ⟨b,v⟩ e
      obtain ⟨ab,uv⟩ := Prod.mk.inj e
      obtain ⟨rfl,s⟩ := Prod.mk.inj uv
      exact Prod.ext (skew_inj p ab (inv_injective (mul_left_cancel s))) rfl
    · simp [Twin,mul_assoc]

variable {i : Ink T} [i.Good] {l : Pen}

private lemma full_move (p : Azimuth m) (pz : Leaf T (Twin m) Z) :
    let F := i.scan (stampLoop T m) (fun x => x) l
    (drumLoop T m).throb F pz (skewTo p.step) =
      (F ⊗ₛ (0 : BS (T.page (Loop m)))).d₁ (0 ⊗ₛ F) := by
  dsimp only
  let a := stampLoop T m
  let b := T.leaf (Fin (2^m))
  symm
  rw [i.scan_tensor_zero _ a, i.zero_tensor_scan a, ← d₁_zero_tensor _ _ (T.page (Fin (2^m))),
    i.zero_tensor_scan b, i.zero_tensor_scan b,
    ← d₁_mv _ _ ((b ⊗ₚ (a ⊗ₚ a)).go (pz ⊗ₚ a) (jumble p).symm),
    i.mv_scan, i.mv_scan, Dial.throb, Dial.tug, i.zero_tensor_scan pz, Dial.lever,
    show (drumLoop T m).leaf = stampLoop T m from rfl, i.mv_scan]
  rfl

variable (h : Weather i m l)
include h

private lemma full_lower (p : Azimuth m) (pz : Leaf T (Twin m) Z) :
    let F := i.scan (stampLoop T m) (fun x => x) l
    0.009 ≤ (drumLoop T m).throb F pz (skewTo p.step) := by
  intro F
  rw [full_move p]
  let a := stampLoop T m
  have f : (F ⊗ₛ (0 : BS (T.page (Loop m)))).Capped 1 := by
    rw [i.scan_tensor_zero _ a, ← h.cap]; exact i.capped_scan ..
  have g : ((0 : BS (T.page (Loop m))) ⊗ₛ F).Capped 1 := by
    rw [i.zero_tensor_scan a, ← h.cap]; exact i.capped_scan ..
  have cost := f.cost g
  have mean : F.mean = 0 := (i.clean_scan ..).mean
  have loud : 0.099 ≤ F.d 0 := h.loud
  rw [d_sq_tensor, mean, mean_zero, d_comm 0 F] at cost
  nlinarith

lemma first (u : Inlet H k) (hm : m ≤ k) (pz : Leaf T (Twin m) Z) :
    ∃ z, 0.006 ≤ (u.coil m l).throb i pz m (skewTo z) := by
  obtain ⟨j⟩ := u.inhabited
  let p := (u.orient j).sub hm
  let F := i.scan (stampLoop T m) (fun x => x) l
  let K := u.mixer.put ((u.coil m l).sound i m)
  have near : F.d₁ K ≤ 0.00001 := by
    rw [d₁_comm, ← u.valid.fixed F (i.clean_scan ..).free]
    exact u.valid.d₁_le fun _ => (d₁_le ..).trans (h.near_full u hm _)
  have e := (h.full_lower p pz).trans ((drumLoop T m).throb_le F K pz _)
  refine ⟨p.step, show 0.006 ≤ (drumLoop T m).throb K pz (skewTo p.step) by linarith⟩

end Weather
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
