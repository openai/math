module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SilkTriangular
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Petal

/-!
# Projection degrees and close-sector sharing
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Silk

open AlgebraicGeometry.Langlands
open Shell

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}
variable {S : Shell r K} {d : Vec r ℝ} {a : Vec r K} {D : Detector r K}

/-- A rational detector coordinate is analytic on each petal; even better,
it lands in the wide disk. -/
lemma z_var (h : D.Works S d) (P : Petal S d a) :
    ∃ z : Vec r (T K r), ∀ x : Leaf K r, x ∘ z = D.z (P.node x) := by
  obtain ⟨y,t,e⟩ := P.analytic
  have aux (f : InRoot r K) : ∃ a : T K r, ∀ x : Leaf K r, x a = f.val (P.node x) := by
    refine ⟨(f.map (MvPolynomial.aeval y).toRingHom).eval t, fun x => ?_⟩
    rw [e]
    change _ = Polynomial.eval (x t) (f.map (MvPolynomial.eval (x ∘ y)))
    have w : MvPolynomial.eval (x ∘ y) =
        x.toRingHom.comp (MvPolynomial.aeval y).toRingHom := by
      refine DFunLike.ext _ _ fun p => ?_
      rw [← MvPolynomial.aeval_eq_eval]
      exact DFunLike.congr_fun (MvPolynomial.comp_aeval y x).symm p
    rw [w, ← Polynomial.map_map]
    exact (Polynomial.eval_map_apply x.toRingHom t).symm
  have single (i) : ∃ a : T K r, ∀ x : Leaf K r, x a = D.z (P.node x) i := by
    obtain ⟨f,g,v⟩ := h.coord i
    obtain ⟨a,ea⟩ := aux f
    obtain ⟨b,eb⟩ := aux g
    obtain ⟨u,rfl⟩ := (isUnit_iff K b).mpr (fun x => by rw [eb]; exact (v _ (P.here x)).1)
    refine ⟨a * ↑u⁻¹, fun x => ?_⟩
    rw [(v _ (P.here x)).2, div_eq_mul_inv, map_mul, ea, ← eb]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]; simp
  choose z ez using single
  exact ⟨z, fun _ => funext (fun i => ez i _)⟩

open TateAlg
lemma z_disc (h : D.Works S d) (P : Petal S d a) :
    ∃ φ : TateAlg (Fin r) K →ₐ[K] T K r,
      ∀ x : Leaf K r, x.comp φ ∘ X = D.z (P.node x) := by
  obtain ⟨z,ez⟩ := z_var h P
  obtain ⟨φ,e⟩ := disk_hom (K := K) z (fun x i => (show D.z (P.node x) i = x (z i) from (congrFun (ez x) i).symm) ▸
    h.disk _ (P.here x) i)
  exact ⟨φ, fun x => funext fun i => by simp [e, ← ez]⟩

lemma signal (h : D.Works S d) (P : Petal S d a)
    {A : Type} [CommRing A] [Algebra K A]
    (u : T K r →ₐ[K] A) (v : TateAlg (Fin r) K →ₐ[K] A) :
    ∃ f : Vec r A, ∀ (x : A →ₐ[K] K) i,
      x (f i) = D.f (D.z (P.node (x.comp u))) (x.comp v ∘ X) i := by
  obtain ⟨z,ez⟩ := z_var h P
  choose f ef using fun i => polyDisk_value (h.poly i) (Sum.elim (u ∘ z) (v ∘ X))
  refine ⟨f, fun x i => ?_⟩
  rw [ef,← ez]
  · rfl
  · rintro (j|j)
    · change ‖((x.comp u) ∘ z) j‖ ≤ _
      rw [ez]
      exact h.disk _ (P.here _) j
    · exact disk_le (x.comp v) j

/-- Sector-pair uniform projection degree. -/
def Shares (D : Detector r K) (P Q : Petal S d a) (c : K) (n : ℕ) : Prop :=
  ∀ x : Leaf K r, ∃ f : Vec r (T K r),
    (∀ (y : Leaf K r) i, y (f i) = D.f (D.z (P.node x)) (D.z (Q.node y)) i) ∧
    Stroke K (c⁻¹ • f) n

lemma scale_le {A : Type} [CommRing A] [Algebra K A] (x : A →ₐ[K] K)
    {c : K} {C : ℝ} (hc : ‖c‖ = Real.exp (-C)) {f : A} :
    ‖x (c⁻¹ • f)‖ ≤ 1 ↔ ‖x f‖ ≤ Real.exp (-C) := by
  rw [map_smul,norm_smul,norm_inv,hc]
  exact inv_mul_le_one₀ (Real.exp_pos _)

variable {P Q : Petal S d a} {c : K}

lemma shares (h : D.Works S d) (P Q : Petal S d a) (hc : ‖c‖ = Real.exp (-D.c)) :
    ∃ n, Shares D P Q c n := by
  obtain ⟨u,v,hp⟩ := hoop_pair K (Fin r)
  obtain ⟨φ,e⟩ := z_disc h Q
  obtain ⟨f,ef⟩ := signal h P u (v.comp φ)
  replace ef : ∀ (z : HoopPt K (Fin r ⊕ Fin r)) i, z (f i) = D.f (D.z (P.node (z.comp u))) (D.z (Q.node (z.comp v))) i := by
    intro z i; rw [ef,← e]; rfl
  have := hoop_dom K (Fin r)
  obtain ⟨n,H⟩ := stroke_constant hp (hoop_par K _) (f := c⁻¹ • f)
    (by simpa using hoop_par K (Fin r ⊕ Fin r))
    Q.color Q.hue.finite P.color (hoop_generates K (Fin r)) (fun z hz j => by
      have close := h.agree _ _ (P.here (z.comp u)) (Q.here (z.comp v))
        (fun i => ef z i ▸ (scale_le z hc).mp (hz i))
      have bl := Petal.bleed close
      exact hoop_blur bl.symm j)
  refine ⟨n,fun x => ?_⟩
  obtain ⟨w,wu,wv⟩ := hp.lift ((Algebra.ofId K (T K r)).comp x) (.id K _)
  refine ⟨w ∘ f, ?_, ?_⟩
  · intro y i
    have eu : (y.comp w).comp u = x := by
      ext a; simp [wu]
    have ev : (y.comp w).comp v = y := by
      ext a; simp [wv]
    change (y.comp w) (f i) = _
    simpa only [eu,ev] using ef (y.comp w) i
  · rw [show c⁻¹ • (w ∘ f) = w ∘ (c⁻¹ • f) from by ext i; simp]
    exact H x w wu wv

lemma Shares.iff {n} (hn : Shares D P Q c n) (h : D.Works S d)
    (hc : ‖c‖ = Real.exp (-D.c)) (x : Leaf K r) :
    0 < n ↔ ∃ y, D.Close (P.node x) (Q.node y) := by
  obtain ⟨f,e,hs⟩ := hn x
  constructor
  · intro hpos
    obtain ⟨y,hy⟩ := hs.solve hpos 0 (by simp)
    have hc' : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ Real.exp_pos _)
    refine ⟨y,fun i => ?_⟩
    have z : y (f i) = 0 := by simpa [hc'] using hy i
    rw [← e,z,norm_zero]
    exact (Real.exp_pos _).le
  · rintro ⟨y,hy⟩
    refine hs.pos y (fun i => (scale_le y hc).mpr ?_)
    rw [e]
    exact (hy i).trans (Real.exp_le_exp.mpr (neg_le_neg h.depths.2.1.le))

lemma leaf_exists (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] (r : ℕ) : Nonempty (Leaf K r) :=
  ⟨(hoop K (Fin r)).eval _ (Polybox.mem_upper _)⟩

lemma shares_total (h : D.Works S d) (B : Bouquet S d a)
    {n : B.I → ℕ} (hn : ∀ j, Shares D P (B.petal j) c (n j))
    (hc : ‖c‖ = Real.exp (-D.c)) :
    D.n ^ r ≤ ∑ j, n j := by
  obtain ⟨x⟩ := leaf_exists K r
  obtain ⟨f,ef⟩ := signal h P ((Algebra.ofId K _).comp x) (.id _ _)
  replace ef (z : TateAlg (Fin r) K →ₐ[K] K) (i) :
      z (f i) = D.f (D.z (P.node x)) (z ∘ X) i := by
    rw [ef, show z.comp ((Algebra.ofId K _).comp x) = x from by ext; simp]
    rfl
  have hc' : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ Real.exp_pos _)
  have hc1 : ‖c‖ ≤ 1 := by simpa [hc] using h.depths.1.le
  have str : Stroke K (c⁻¹ • f) (D.n ^ r) := by
    have st := (h.monic _ (h.disk _ (P.here x))).stroke h.pos f ef
    simpa using st.shrink hc1 hc' (g := c⁻¹ • f) (by simp [hc'])
  choose g eg sg using fun j => hn j x
  choose φ e using fun j => z_disc h (B.petal j)
  refine str.le_sum (Parameters.disk K _) sg φ ?_ ?_
  · intro j i
    have := hoop_dom K (Fin r)
    suffices h : φ j (f i) = g j i by simp [h]
    refine eq_of_pts K (fun y => ?_)
    rw [eg, ← e]
    exact ef (y.comp (φ j)) i
  · intro z hz
    obtain ⟨v,hv,ev⟩ := h.visible _ _ (P.here x) (inDisk_pt z) (fun i => by
      rw [← ef]
      exact (scale_le z hc).mp (hz i))
    obtain ⟨j,y,rfl⟩ := B.cover v hv
    exact ⟨j,y,disk_hom_ext (fun i => congrFun ((e j y).trans ev) i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk
