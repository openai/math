module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.VolumeTrace
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ConeIntegral
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ConeDifferential

/-!
# Singular cohomology regulator calculation

On the square of the Kuga scheme, we consider a cyclotomic sum of products
of symbol differentials. This gives a singular class C. We show:

* it maps to zero by the diagonal;
* given a lift to cone cohomology represented by the same differential,
  its difference with its conjugate, after tracing, gives our β-form expression.

Parent steps:

* To show C is a rational DA class, hence defines a map from a Tate object.
* To take as lift the canonical `F` lift, and check the assertion on its
  representative via bottom forms.
* To project to modular homology, where the image is well-defined since
  kernel of the boundary gets killed there. This gives the exact regulator
  in systems.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Elliptic Kernel Modular Params Analytic Form Cell

variable {O : Orbit} (p : Params O) (X : Model p.M) (m : ℕ)
  [GaloisTheory] [DrCmp]

/-- The symbol classes. -/
def symbol (r : Rows p.M) : Hs (X.kuga m) (mid m) :=
  formH (mid m) (p.ω X m r)

/-- The regulator input. -/
def crestH : Hs (square X m) (top m) :=
  formH (top m) (p.crest X m)

omit [GaloisTheory] [DrCmp] in
theorem mid_twice (m : ℕ) : mid m + mid m = top m := rfl

theorem crestH_eq :
    crestH p X m =
      ∑ u, p.α u • prod (mid_twice m)
        (symbol p X m (p.leftRows u)) (symbol p X m (p.rightRows u)) := by
  have h (r s) : Form.d (prodForm (p.ω X m r) (p.ω X m s)) = 0 :=
    prodForm_closed (d_ω ..) (d_ω ..)
  rw [crestH, crest, formH_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [formH_smul _ _ (h ..), symbol, symbol,
      prod_formH (mid_twice m) (ωDeg ..) (d_ω ..) (d_ω ..)]
  · intro u _
    rw [map_smul, h, smul_zero]

variable (z : FreeAbelianGroup ℤ)

abbrev diag := diagMap X m p.D z
abbrev crown := cone (diag p X m z)
abbrev crowned := H (crown p X m z) (top m)
abbrev edge : Tall X m →ₗ[ℂ] crowned p X m z :=
  delta (diag p X m z) (pen_succ m)
abbrev tip : crowned p X m z →ₗ[ℂ] Hs (square X m) (top m) :=
  hPull (inCone (diag p X m z))

theorem diag_crestH : hPull (diag p X m z) (crestH p X m) = 0 := by
  rw [crestH, diag, diagMap, ← zp_eq, zp_formH _ _ (d_crest ..),
    diagonal_crest, formH_zero]

omit [GaloisTheory] [DrCmp] in
theorem exact_edge_tip : Function.Exact (edge p X m z) (tip p X m z) :=
  exact_δS_pullS _ _ _ _

theorem crestHin : crestH p X m ∈ Set.range (tip p X m z) :=
  (exact_pullS_pullS _ _ _ _ _).mp (diag_crestH ..)

def branchSum : QForm (X.kuga m) :=
  ∑ u, p.α u • stem X m (p.β X m u)

omit [DrCmp] in
theorem branchSum_closed : Form.d (branchSum p X m) = 0 := by
  simp [branchSum, stem_closed X m (d_β ..)]

omit [DrCmp] in
theorem pull_mediator :
    formPull (diagonal X m p.D z) (p.mediator X m) =
      normTwo m • (multiplier m z : ℂ) • branchSum p X m :=
  diagonal_mediator ..

def style : Tall X m :=
  normTwo m • (multiplier m z : ℂ) • formH (pen m) (branchSum p X m)

theorem regulator_diff {b : crowned p X m z}
    (h : ConeIntegral b (p.crest X m)) :
    b - barH b = edge p X m z (style p X m z) := by
  calc
    _ = edge p X m z (formH (pen m) (formPull (diagonal X m p.D z) (p.mediator X m))) :=
      ConeIntegral.difference (pen_succ m) h (d_mediator ..) (by
        simp [pull_mediator, branchSum_closed])
    _ = _ := by
      rw [style, pull_mediator, formH_smul, formH_smul _ _ (branchSum_closed ..)]
      rw [map_smul, branchSum_closed, smul_zero]

variable (s : Tower X) {V : Type*} [AddCommGroup V] [Module ℂ V]
  (proj : HY X →ₗ[ℂ] V)

theorem project_style (hz : weight m z ≠ 0) :
    ∃ r : ℚ, r ≠ 0 ∧
      proj (s.trace m (style p X m z)) =
        ((r : ℂ) * normTwo m) •
          ∑ u, p.α u • proj (formH 1 (p.β X m u)) := by
  obtain ⟨c,hc,g⟩ := s.trace_stem m
  refine ⟨multiplier m z * c, mul_ne_zero (multiplier_ne m z hz) hc, ?_⟩
  rw [style, branchSum, formH_sum]
  · simp only [map_smul, map_sum, formH_smul _ _ (stem_closed X m (d_β ..)),
      g _ (d_β ..), Rat.cast_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [smul_smul]
    congr 1
    ring
  · intro u _
    rw [map_smul, stem_closed X m (d_β ..), smul_zero]

omit [GaloisTheory] in
theorem project_trace_kill (gen : Generated) (low : Low X m p.D z)
    (inv : ∀ x, proj (sp (X.diamondY p.D) x) = proj x)
    (x) (hx : edge p X m z x = 0) :
    proj (s.trace m x) = 0 := by
  refine low.kill_delta gen (proj.comp (s.trace m)) (fun y => ?_) x hx
  change proj (s.trace m (diam X m p.D y)) = proj (s.trace m y)
  rw [Tower.trace_diam, inv]

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
