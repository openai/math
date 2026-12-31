module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.FrameExists
public import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Label
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs

/-!
# Detecting unramified from crystalline bases
-/

public section

namespace OAI.NumberTheory.Langlands.LocalWD.PhiRing

open WeilDegree LocalWeil Module

set_option autoImplicit false

variable {k K S L : Type} [Field k] [CharZero k]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [CommRing S] [Algebra k S] [Field L] [Algebra k L]
  {m : Type} [Fintype m] [DecidableEq m]
  {X : FRep k (AbsGal K)}
  {C : PhiRing k K S L} {b : Basis m k X} {Y : Matrix m m S}
  {D : WD k (LocalWeil K)} {c : Basis m k D} {h : C.IsBasis b Y}

theorem frob_induction {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (P : W → Prop) (hi : ∀ g, deg g = 0 → P g) (hf : P (frob W))
    (mul : ∀ g h, P g → P h → P (g*h)) (inv : ∀ g, P g → P g⁻¹) (g) : P g :=
  let H : Subgroup W :=
    { carrier := {g | P g}
      one_mem' := hi 1 (by simp)
      mul_mem' := mul _ _
      inv_mem' := inv _ }
  have hg : g / frob W ^ deg g ∈ H := hi _ (by simp)
  show g ∈ H from div_mul_cancel g _ ▸ H.mul_mem hg (H.zpow_mem (show frob W ∈ H from hf) (deg g))

theorem weight_frob : weight (frob (LocalWeil K)) = absResDegree K := by simp [weight]

omit [CharZero k] in
theorem act_inertia (w) (hw : deg w = 0) :
    C.act b (toGalois K w) Y = C.weil b w Y := by
  rw [act_eq, weight, hw, zero_mul, zpow_zero]
  rfl

namespace IsBasis.Specializes

theorem exists_frob [IsAlgClosed k] (g : h.Specializes c) :
    ∃ F, F ^ absResDegree K = D.r.ρ (frob (LocalWeil K)) ∧
      ∃ B, ∃ hb : C.IsBasis b B, Stripped hb c F := by
  obtain ⟨F,hF,hN,-⟩ := D.exists_frobRoot rfl (frob _) (by simp)
  simp only [deg_frob, Int.toNat_one, mul_one] at hF
  exact ⟨F, hF, g.strip _ (absResDegree_pos _) weight_frob F hF hN⟩

theorem exists_crystalline [IsAlgClosed k] (g : h.Specializes c) (hu : D.Unramified) :
    ∃ B : Matrix m m S, IsUnit B ∧ B.map C.d = 0 ∧ ∀ g, C.act b g B = B := by
  obtain ⟨F,hF,B,hb,hg⟩ := g.exists_frob
  refine ⟨B, hb.unit, ?_, hb.period.invariant_iff.mpr ?_⟩
  · rw [← hb.mul_N, hg.N_eq, hu.1, map_zero, Matrix.mul_zero]
  · apply frob_induction
    · intro w hw
      have he : D.r.ρ w = 1 := hu.2 ((WeilDegree.mem_inertia _).mpr hw)
      rw [act_inertia w hw, ← hb.mul_T, hg.T_eq w (by rw [he]; exact Commute.one_right _),
        he, map_one, Matrix.mul_one]
    · exact hg.act_eq_self _ weight_frob hF
    · intro w v hw hv; rw [map_mul, act_mul, hv, hw]
    · intro w hw
      nth_rw 1 [← hw]
      rw [← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one]

theorem unramified (g : h.Specializes c)
    (hd : Y.map C.d = 0) (ha : ∀ σ, C.act b σ Y = Y) :
    D.Unramified := by
  constructor
  · apply mat_injective (R := L) (b := c) (c := c)
    rw [← g.eps_N, N, hd, Matrix.mul_zero, map_zero]
    exact Matrix.ext fun _ _ => map_zero C.eps
  · intro w hw
    change D.r.ρ w = 1
    have he : h.T w = 1 := h.cancel (by
      rw [mul_T, ← act_inertia w ((WeilDegree.mem_inertia _).mp hw), ha, Matrix.mul_one])
    apply mat_injective (R := L) (b := c) (c := c)
    rw [← g.eps_T, he, map_one_mat]
    exact (mat_id _).symm

theorem matrix (g : h.Specializes c) (ha : ∀ σ, C.act b σ Y = Y)
    (M : Matrix m m k)
    (hm : Y.map ⇑(C.φ ^ absResDegree K) * M.map (algebraMap k S) = Y) :
    LinearMap.toMatrix c c (D.r.ρ (frob (LocalWeil K))) = M := by
  have he : h.T (frob _) = M.map (algebraMap k S) := h.cancel (by
    apply Matrix.map_injective (C.φ ^ absResDegree K).injective
    beta_reduce
    rw [mul_T, Matrix.map_mul]
    have hf := ha (toGalois K (frob _))
    rw [act_eq, weight_frob, zpow_natCast] at hf
    rw [hf, show (M.map (algebraMap k S)).map ⇑(C.φ ^ absResDegree K) = M.map (algebraMap k S)
      from Matrix.ext fun _ _ => (C.φ ^ absResDegree K).commutes _, hm])
  apply Matrix.map_injective (algebraMap k L).injective
  refine (g.eps_T _).symm.trans ?_
  rw [he]
  exact Matrix.ext fun _ _ => C.eps.commutes _

theorem of_iso {D' : WD k (LocalWeil K)} (g : h.Specializes c) (hi : D.Iso D') :
    ∃ c' : Basis m k D', h.Specializes c' := by
  obtain ⟨f⟩ := hi
  let e : D ≃ₗ[k] D' := f.r.toLinearEquiv
  have he (u : End k D) (v : End k D') (hz : ∀ x, e (u x) = v (e x)) :
      mat L c c u = mat L (c.map e) (c.map e) v := by
    ext i j
    apply congrArg (algebraMap k L)
    change LinearMap.toMatrix c c u i j = LinearMap.toMatrix (c.map e) (c.map e) v i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply,
      ← hz, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact ⟨_, fun w => (g.eps_T w).trans (he _ _ (f.intertwine w)),
    g.eps_N.trans (he _ _ f.map_N)⟩

end IsBasis.Specializes

variable (b c)

theorem specializes_of_frame (F : C.comparison.HasFrame X D) :
    ∃ Y, ∃ h : C.IsBasis b Y, h.Specializes c := by
  let G := F.some.rebase b c
  have h : C.IsBasis b G.Y :=
    ⟨⟨⟨_, _, G.inv.mul_inv, G.inv.inv_mul⟩, rfl⟩, G.smooth⟩
  refine ⟨G.Y, h, fun w => ?_, ?_⟩
  · rw [show h.T w = mat S c c (D.r.ρ w)
        from h.cancel ((h.mul_T w).trans (G.weil w)), map_mat]
  · rw [show h.N = mat S c c D.N from h.cancel (h.mul_N.trans G.mono), map_mat]

omit [Fintype m] [DecidableEq m] in
include b in
theorem aligned_basis (F : C.comparison.HasFrame X D) :
    Nonempty (Basis m k D) := by
  have hd : finrank k D = finrank k X := F.some.dim
  exact ⟨b.map (LinearEquiv.ofFinrankEq _ _ hd.symm)⟩

end OAI.NumberTheory.Langlands.LocalWD.PhiRing
