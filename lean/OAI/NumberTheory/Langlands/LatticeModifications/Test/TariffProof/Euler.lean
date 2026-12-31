module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.MassSplit

/-!
# Packet cost interpolation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
open DG Lab _root_.CategoryTheory Limits

variable {ι σ : Type} {S : Test ι} {d : ℕ} {C : DGCat.{0}} [Stable C]
  [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι}

private theorem scale (r : S.Rich d) (P : Price C.triCat) (X : (S.Rep C).Obj)
    {a u} (l : S.label a = S.label u) (e : S.rank u = 1) :
    P.Z ((S.atPacket C a).obj X) = S.rank a * P.Z ((S.atPacket C u).obj X) := by
  let Y (a : S.Packet) := (S.atPacket C a).obj X
  let δ a := P.Z (Y a) - S.rank a * P.Z (Y u)
  have zero : δ u = 0 := by simp [δ,e]
  have split {a b c} (l : S.label a = S.label b) (l' : S.label a = S.label c)
      (h : S.rank a = S.rank b + S.rank c) :
      δ a = δ b + δ c ∧ P.mass (Y b) ≤ P.mass (Y a) := by
    obtain ⟨i⟩ := r.split l l' h
    have := preservesBinaryBiproducts_of_preservesBinaryProducts X.h
    let j : Y a ≅ (Y b ⊞ Y c) := X.h.mapIso i ≪≫ X.h.mapBiprod _ _
    constructor
    · unfold δ
      rw [P.Z_iso j, P.add (C.triCat.biprod_tri ..).ext, h, Complex.ofReal_add]
      ring
    rw [P.mass_iso j, P.mass_biprod]
    exact le_add_of_nonneg_right (P.mass_nonneg _)
  let T := Set.range (fun b : {b // S.label b = S.label u} => ‖δ b.val‖)
  have bound : BddAbove T := by
    refine ⟨P.mass (Y u) + P.mass (Y u), ?_⟩
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    change ‖δ b‖ ≤ _
    obtain ⟨n,h⟩ := exists_nat_gt (S.rank b)
    induction n generalizing b with
    | zero => exact ((r.rank_nonneg b).not_gt (by simpa using h)).elim
    | succ n ih =>
      by_cases k : S.rank b ≤ 1
      · obtain ⟨c,hc,p⟩ := r.realize (S.label u) _ (sub_nonneg.mpr k)
        refine (norm_sub_le ..).trans (add_le_add ((P.norm_Z_le_mass _).trans
          (split hb.symm hc.symm (by rw [p,e,add_sub_cancel])).2) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r.rank_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) k).trans (P.norm_Z_le_mass _)
      obtain ⟨c,hc,p⟩ := r.realize (S.label u) _ (sub_nonneg.mpr (le_of_not_ge k))
      rw [(split hb (hb.trans hc.symm) (by rw [p,e,add_sub_cancel])).1, zero, zero_add]
      apply ih _ hc
      rwa [p, sub_lt_iff_lt_add, ← Nat.cast_succ]
  have mem : ‖δ a‖ ∈ T := ⟨⟨a,l⟩,rfl⟩
  have half : sSup T ≤ sSup T / 2 := by
    apply csSup_le ⟨_,mem⟩
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    obtain ⟨c,hc,p⟩ := r.realize (S.label b) _ (add_nonneg (r.rank_nonneg b) (r.rank_nonneg b))
    have le : ‖δ c‖ ≤ sSup T := le_csSup bound ⟨⟨c,hc.trans hb⟩,rfl⟩
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    simpa [(split hc hc p).1, ← two_mul] using le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((le_csSup bound mem).trans (by linarith)))

variable [Probe.PricingAPI] (P : {p : Price C.triCat // p.Complete})
  {α : Probe.Pencil g S.T} {w : σ → ℂ}

omit [Probe.PricingAPI] in
theorem eval_iso (a : S.Staged α s) (x : σ → ℚ) :
    ∃ u, S.rank u = 1 ∧ S.label u = s.label x ∧
      ∀ X, Nonempty ((Probe.tests ℚ g C x).obj ((α.pre C).obj X) ≅ (S.atPacket C u).obj X) := by
  obtain ⟨u,h,l,⟨i⟩⟩ := a x
  exact ⟨u,h,l,fun X => ⟨X.h.mapIso i⟩⟩

private theorem eval_poly (a : S.Staged α s) (X : (S.Rep C).Obj) :
    ∃ p : MvPolynomial σ ℂ,
      (∀ x, ∃ u, S.rank u = 1 ∧ S.label u = s.label x ∧
        P.val.Z ((S.atPacket C u).obj X) = MvPolynomial.eval (rc (qr x)) p) ∧
      ∀ w ∈ Probe.upper,
        (Probe.price g P w).Z ((α.pre C).obj X) = MvPolynomial.eval (-w) p := by
  obtain ⟨p,-,e,t⟩ := (Probe.model g P).charge ((α.pre C).obj X)
  refine ⟨p,fun x => ?_, t⟩
  obtain ⟨u,h,l,i⟩ := eval_iso (C := C) a x
  refine ⟨u,h,l,?_⟩
  rw [← P.val.Z_iso (i X).some, e, show rc (qr x) = (fun i => (x i : ℂ)) by ext; simp]

theorem charge_of_represents (a : S.Staged α s) (hw : w ∈ Probe.upper)
    {X} {q} (h : S.Represents P.val X q) :
    (Probe.price g P w).Z ((α.pre C).obj X) = MvPolynomial.eval (-(s.route w)) q := by
  obtain ⟨p,e,t⟩ := eval_poly P a X
  suffices p = s.route.pull q by rw [t w hw, this, Route.eval_pull]
  apply (orthant σ).determining_qpos.ext
  rintro _ ⟨x,-,rfl⟩
  obtain ⟨u,k,l,y⟩ := e x
  rw [← y, h u, k, Complex.ofReal_one, one_mul, l]
  simpa using (s.route.eval_pull (- rc (qr x)) q).symm

theorem represents [Supply] [RoofLaw] (r : S.Rich d) (X : (S.Rep C).Obj) :
    S.Represents P.val X (S.euler P.val X) := by
  have := r.finite
  obtain ⟨τ,i,t,ht,-,b,⟨α⟩,-⟩ := cover r S.cone.base_mem
  obtain ⟨p,e,-⟩ := eval_poly P α.staged X
  obtain ⟨f,q⟩ := t.mat.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  apply Classical.epsilon_spec
  refine ⟨Euler.pull (- rc (qr (f t.origin))) (cx (rx f)) p, fun a => ?_⟩
  obtain ⟨u,k,l,y⟩ := e (f (S.label a - t.origin))
  have lab : S.label a = S.label u := by
    rw [l, Stencil.label, ← LinearMap.comp_apply, q]
    simp
  rw [scale r P.val X lab k, y, Euler.eval_pull, cx_rc, rx_qr]
  simp [sub_eq_neg_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
