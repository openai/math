module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Spring
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Collect

/-!
# Restore a spring through covariance reinstall
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Arc
open Voice Rule Filter Topology
variable {l u w : ℝ}

variable [SurfaceTheorem] {t : ℝ} {H₀ : M.Rect m.A.pos J.pos}

/-- Roll back change in covariance by collecting from temporary spire. -/
abbrev reel (t : ℝ) (J : Shape) (T : Rule m E) :=
  D.collect (D.spire m.A J) (fun _ => .inl (t^2 • M.eye Unit))
    (T.extend (.plus m J))

omit [SurfaceTheorem] in
lemma reel_len (m : Machine D.P) (J : Shape) (pt : t ∈ Set.Ioc 0 1) :
    D.paylen (D.spire m.A J) (fun _ => .inl (t^2 • M.eye Unit)) = M.crop J.pos (t^2) :=
  D.spire_len _ _ (pow_pos pt.1 _) (pow_le_one₀ pt.1.le pt.2)

lemma reel_mass (fr : D.Free (D.climb m J))
    (hx : D.Legal (m.plus J) (M.restore X H₀ t))
    (pt : t ∈ Set.Ioc 0 1) (ht : D.Formula T) :
    D.mass (reel t J T) (M.restore X H₀ t) =
      D.mass T (X + H₀*H₀ᴴ) * M.crop J.pos (t^2) := by
  classical
  have hp := pow_pos pt.1 2
  have hr : Ripe M (t^2 • M.eye Unit) := by
    refine ⟨M.pd_eye.smul hp,?_⟩
    simpa [sub_smul,M.eye_eq] using M.psd_eye (ι := Unit) |>.smul
      (sub_nonneg.mpr (pow_le_one₀ pt.1.le pt.2 (n := 2)))
  have cr : D.Cross (m.plus J) (D.spire m.A J) (M.restore X H₀ t)
      (M.attach (X+H₀*H₀ᴴ) ((2/t) • H₀) ((4*((t^2)⁻¹-1)) • M.eye _)) :=
    ⟨hx,D.spire_spread _ _, by
      rw [D.spire_queries, M.resp_restore]
      exact M.pd_eye.smul hp,
      by rw [D.spire_queries]; exact (M.install_restore _ _ pt.1.ne').symm⟩
  have e : M.resp (M.restore X H₀ t) (D.L.queries (D.spire m.A J)) =
      M.tile _ (t^2 • M.eye Unit) := by
    rw [D.spire_queries,M.resp_restore]
    ext i j : 1
    by_cases h : i = j <;> simp [ModeAlg.tile,h,M.eye_apply]
  rw [reel, cr.collect_mass hr e (ht.extend (.plus m J)),
    D.spire_fare _ _ hp (M.resp_restore ..)]
  exact congrArg (· * _) (cr.post.mass_extend fr ht)

lemma restore_ray (fr : D.Free (D.climb m J))
    (hx : D.Legal (m.plus J) (M.restore X H₀ t))
    (pt : t ∈ Set.Ioc 0 1) (ht : D.Formula T)
    (F : M.Rect m.A.pos J.pos) {z} (hz : 0 ≤ z) :
    D.mass (reel t J T) (ModeShift (M.restore X H₀ t) (fromRows F 0) z) =
      D.mass T (ModeShift (X + H₀*H₀ᴴ) F z) * M.crop J.pos (t^2) := by
  have g := hx.mode (fromRows F 0) hz
  have e : ModeShift (M.restore X H₀ t) (fromRows F 0) z =
      M.restore (ModeShift X F z) H₀ t := by
    rw [ModeShift,M.gram_rows, ← M.attach_smul,ModeAlg.restore,ModeAlg.spread,
      ← M.attach_add]
    simp only [conjTranspose_zero, Matrix.mul_zero, smul_zero, add_zero]
    rfl
  rw [e] at g ⊢
  rw [reel_mass fr g pt ht, ModeShift, add_right_comm X]
  rfl

lemma Spring.rewind
    (s : D.Spring (X + H₀*H₀ᴴ) F T l u w)
    (fr : D.Free (D.climb m J))
    (hx : D.Legal (m.plus J) (M.restore X H₀ t))
    (pt : t ∈ Set.Ioc 0 1) (ht : D.Formula T) :
    Nonempty (D.Spring (M.restore X H₀ t) (fromRows F 0) (T.extend (.plus m J)) l u w) := by
  let C := (D.L.batch (D.spire m.A J) (fun _ => .inl (t^2 • M.eye Unit))).code
  let a := tAssoc E s.G C
  have lenC : len N C = M.crop J.pos (t^2) := reel_len m J pt
  have hp : 0 < M.crop J.pos (t^2) := Real.rpow_pos_of_pos (pow_pos pt.1 _) _
  have g : D.Formula (reel t J s.Z) := formula_collect (s.good.extend _) ..
  refine ⟨⟨_,?_,_,g.push a.hom,?_,?_,?_⟩⟩
  · rw [len_tObj,lenC]; exact mul_pos s.pos hp
  · rw [hx.mass_push_iso g,reel_mass fr hx pt s.good,len_tObj,lenC,← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.upper hp.le
  · have z := s.good.inf (ht.amplify (⊤ : Sb s.G))
    have k : D.Formula (reel t J (s.Z ⊓ T.amplify ⊤)) := formula_collect (z.extend _) ..
    refine le_trans ?_ (hx.weigh_mono (k.push a.hom) ((g.push a.hom).inf
      ((ht.extend _).amplify _)) ?_)
    · rw [hx.mass_push_iso k,reel_mass fr hx pt z,len_tObj,lenC,← mul_assoc]
      exact mul_le_mul_of_nonneg_right s.overlap hp.le
    · refine le_inf (fun _ _ => Mor.push_mono _ (collect_mono (fun _ _ => inf_le_left) ..))
        (fun n i => ?_)
      have hle : reel t J (s.Z ⊓ T.amplify ⊤) n i ≤
          wing (wing ((T.extend (.plus m J)) n i) (⊤ : Sb s.G)) (⊤ : Sb C) :=
        (collect_le (z.extend (.plus m J)) ..).trans (Wings.wing_mono inf_le_right le_rfl)
      refine (Mor.push_mono _ hle).trans ?_
      erw [Wings.wing_chain,Sb.top_tensor_top]
      exact le_rfl
  · filter_upwards [s.ray,self_mem_nhdsWithin] with z h (hpz : 0 < z)
    rw [hx.mass_push_iso g,(hx.mode _ hpz.le).mass_push_iso g,
      reel_mass fr hx pt s.good, restore_ray fr hx pt s.good F hpz.le, ← sub_mul,
      len_tObj,lenC,← mul_assoc _ _ (M.crop _ _)]
    exact mul_le_mul_of_nonneg_right h hp.le

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
