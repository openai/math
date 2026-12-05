module
public import OAI.Yamabe.Boundary.TransmissionFlat
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.Boundary.TransmissionAlgebra
import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace
import OAI.Yamabe.Boundary.PoissonExtension

namespace OAI

/-!
Three operators (whole, left, right) compatible with cutting,
exactly flat in the product collar.
-/

noncomputable section

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Boundary.Transmission

open TorusCap Jet Manifolds Sobolev Function Filter

local notation "Y" => UnitAddTorus (Fin 3)

sobDomain L
sobDomain R
sobDomain X
variable [CompactSpace L] [CompactSpace R] [CompactSpace X]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Three operators compatible with cutting. -/
structure CompatibleOperators
    (g : Glue L R X Y) (V : VectorBundleGluing L R X Y E) (W : VectorBundleGluing L R X Y F)
    (m : ℕ) (σ : Fin 4 → E →L[ℝ] F)
    (DX : V.whole.bundle.SobolevSections (m+1) →L[ℝ] W.whole.bundle.SobolevSections m)
    (DL : V.left.bundle.SobolevSections (m+1) →L[ℝ] W.left.bundle.SobolevSections m)
    (DR : V.right.bundle.SobolevSections (m+1) →L[ℝ] W.right.bundle.SobolevSections m) : Prop where
  good : g.Regular
  source : V.Compatible g
  target : W.Compatible g
  comm (u) : DL.prodMap DR (V.splitSobolev g (m+1) u) = W.splitSobolev g m (DX u)
  left : Flat σ g.leftTube V.left W.left DL
  right : Flat σ g.rightTube V.right W.right DR

@[expose] def cut (g : Glue L R X Y) (V : VectorBundleGluing L R X Y E) (m : ℕ) :
    Cut m E (V.whole.bundle.SobolevSections m) (V.left.bundle.SobolevSections m × V.right.bundle.SobolevSections m) where
  res := V.splitSobolev g m
  jump i := jump (V.left.normalJet g.leftTube m i) (V.right.normalJet g.rightTube m i)

variable
  {g : Glue L R X Y} {V : VectorBundleGluing L R X Y E} {W : VectorBundleGluing L R X Y F}
  {m : ℕ} [HighOrder m] {σ : Fin 4 → E →L[ℝ] F}
  {DX : V.whole.bundle.SobolevSections (m+1) →L[ℝ] W.whole.bundle.SobolevSections m}
  {DL : V.left.bundle.SobolevSections (m+1) →L[ℝ] W.left.bundle.SobolevSections m}
  {DR : V.right.bundle.SobolevSections (m+1) →L[ℝ] W.right.bundle.SobolevSections m}

omit [Domain L] [Domain R] [Domain X] [CompactSpace L] [CompactSpace R] [CompactSpace X]
    [FiniteDimensional ℝ E] [HighOrder m] in
theorem cut_jump (u : V.left.bundle.SobolevSections m × V.right.bundle.SobolevSections m) (i : ℕ) :
    (cut g V m).jump i u =
      V.left.normalJet g.leftTube m i u.1 - V.right.normalJet g.rightTube m i u.2 := rfl

omit [Domain L] [Domain R] [Domain X] [CompactSpace L] [CompactSpace R] [CompactSpace X]
    [FiniteDimensional ℝ E] [HighOrder m] in
theorem cut_below (u : V.left.bundle.SobolevSections m × V.right.bundle.SobolevSections m) (j : ℕ) :
    (cut g V m).VanishingJumpsBelow j u ↔
    ∀ i < j, V.left.normalJet g.leftTube m i u.1 = V.right.normalJet g.rightTube m i u.2 := by
  simp only [Cut.VanishingJumpsBelow, cut_jump, sub_eq_zero]

omit [Domain X] [CompactSpace X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [HighOrder m] in
theorem Flat.germ {t : Tube X Y} {V : FramedVectorBundle X Y E} {W : FramedVectorBundle X Y F}
    {D : V.bundle.SobolevSections (m+1) →L[ℝ] W.bundle.SobolevSections m} (h : Flat σ t V W D) (u : V.bundle.SobolevSections (m+1)) :
    W.inTubeFrame t (D u) =ᶠ[nb t.side] flatD σ t.side (V.inTubeFrame t u) := by
  obtain ⟨δ, hδ, hf⟩ := h.formula
  filter_upwards [dom_mem_nb t, (nb_basis t.side).mem_of_mem hδ] with z hz hz'
  exact hf u z hz (abs_lt.mpr ((span_side t.side hδ ▸ hz'.1).1))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem CliffordRelation.normal {τ : Fin 4 → F →L[ℝ] E} (h : CliffordRelation σ τ) (v : E) :
    τ 0 (σ 0 v) = -v := by
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [two_smul ℝ, h 0 0, ite_eq_left rfl, neg_smul, smul_neg]

theorem cut_exact (hg : g.Regular) (hv : V.Compatible g) :
    (cut g V m).Exact where
  inj := BundleGluing.splitSobolev_injective hg hv
  image x := by
    rw [cut_below]
    exact BundleGluing.mem_range_splitSobolev_iff hg hv x
  lift hi z := by
    obtain ⟨p,hp,hz⟩ := FramedBundle.exists_normalJet_section hg.regular_leftTube hv.left hi
    refine ⟨(p z, 0), ?_, ?_⟩
    · rw [cut_below]
      intro j hj
      exact (hz j (hj.trans hi) hj.ne z).trans (map_zero _).symm
    · rw [cut_jump]
      dsimp only
      rw [hp, map_zero, sub_zero]

/-- The jump of a residual sees only the normal coefficient
once lower field jumps vanish. -/
private theorem flat_jump {s t : Side} {f g : TorusCylinder → E} {i : ℕ} (hi : i < m)
    (h : MatchingJets (m+1) (i+1) s f t g) (k) :
    coeff s (flatD σ s f) i k - coeff t (flatD σ t g) i k =
      σ 0 (coeff s f (i+1) k - coeff t g (i+1) k) := by
  have ht := match_sum (u := Finset.univ) (show i+1 ≤ m from hi)
    (fun j _ => (h.dt hi (Hexagonal.e j)).clm (σ j.succ))
  unfold flatD
  rw [(h.left.dn.clm (σ 0)).coeff_add ht.left hi,
    (h.right.dn.clm (σ 0)).coeff_add ht.right hi,
    ht.agrees i (Nat.lt_succ_self _), Pi.add_apply, Pi.add_apply,
    add_sub_add_right_eq_sub,
    h.left.dn.coeff_clm _ hi, h.right.dn.coeff_clm _ hi,
    h.left.coeff_dn hi, h.right.coeff_dn hi, map_sub]

omit [Domain X] [CompactSpace X] in
private theorem match_of_below (hg : g.Regular) (hv : V.Compatible g)
    {i : ℕ} (hi : i ≤ m)
    {u} (hu : (cut g V m).VanishingJumpsBelow i u) :
    MatchingJets m i g.leftTube.side (V.left.inTubeFrame g.leftTube u.1) g.rightTube.side (V.right.inTubeFrame g.rightTube u.2) where
  left := FramedBundle.regGerm hg.regular_leftTube hv.left _
  right := FramedBundle.regGerm hg.regular_rightTube hv.right _
  le := hi
  agrees j hj := by
    rw [cut_below] at hu
    rw [← FramedBundle.coef_normalJet hg.regular_leftTube hv.left (hj.trans_le hi),
      ← FramedBundle.coef_normalJet hg.regular_rightTube hv.right (hj.trans_le hi), hu j hj]

omit [Domain X] [CompactSpace X] in
private theorem cut_jump_coef (hg : g.Regular) (hv : V.Compatible g) {i : ℕ} (hi : i < m) (u k) :
    ((cut g V m).jump i u).coef k =
      coeff g.leftTube.side (V.left.inTubeFrame g.leftTube u.1) i k -
        coeff g.rightTube.side (V.right.inTubeFrame g.rightTube u.2) i k := by
  rw [cut_jump, Modes.coef_sub,
    FramedBundle.coef_normalJet hg.regular_leftTube hv.left hi,
    FramedBundle.coef_normalJet hg.regular_rightTube hv.right hi]
  rfl

omit [Domain X] [CompactSpace X] in
theorem CompatibleOperators.tri (h : CompatibleOperators g V W m σ DX DL DR) :
    TriangularJumps (cut g V (m+1)) (cut g W m) 1 (σ 0) DX (DL.prodMap DR) where
  order := rfl
  comm := h.comm
  top {i} hi {u} hu k := by
    have him : i+1 < m+1 := Nat.succ_lt_succ hi
    rw [cut_jump_coef h.good h.target hi,
      cut_jump_coef h.good h.source him]
    rw [show DL.prodMap DR u = (DL u.1, DR u.2) from rfl]
    dsimp only
    rw [coeff_congr (h.left.germ _), coeff_congr (h.right.germ _)]
    exact flat_jump hi (match_of_below h.good h.source him.le hu) k

variable {τ : Fin 4 → F →L[ℝ] E} {k : ℤ}

/-- Dirac with jump boundary condition. -/
theorem CompatibleOperators.one_jump (h : CompatibleOperators g V W m σ DX DL DR)
    (hστ : CliffordRelation σ τ) (hτσ : CliffordRelation τ σ)
    (hd : HasIndex DX k) :
    HasIndex ((DL.prodMap DR).prod ((cut g V (m+1)).jump 0)) k := by
  have hV := cut_exact (m := m+1) h.good h.source
  have hW := cut_exact (m := m) h.good h.target
  exact hd.of_quasi <| h.tri.quasi hV hW (hV.low_one (by omega)) (-τ 0)
    (fun _ => by rw [neg_apply, hστ.normal, neg_neg])
    (fun _ => by rw [neg_apply, map_neg, hτσ.normal, neg_neg])

variable
  {PX : V.whole.bundle.SobolevSections (m+2) →L[ℝ] W.whole.bundle.SobolevSections (m+1)}
  {normalChart : V.left.bundle.SobolevSections (m+2) →L[ℝ] W.left.bundle.SobolevSections (m+1)}
  {PR : V.right.bundle.SobolevSections (m+2) →L[ℝ] W.right.bundle.SobolevSections (m+1)}
  {NX : W.whole.bundle.SobolevSections (m+1) →L[ℝ] V.whole.bundle.SobolevSections m}
  {NL : W.left.bundle.SobolevSections (m+1) →L[ℝ] V.left.bundle.SobolevSections m}
  {NR : W.right.bundle.SobolevSections (m+1) →L[ℝ] V.right.bundle.SobolevSections m}

/-- Laplacian with full jump boundary conditions. -/
theorem CompatibleOperators.two_jump (h : CompatibleOperators g V W (m+1) σ PX normalChart PR)
    (h' : CompatibleOperators g W V m τ NX NL NR)
    (hστ : CliffordRelation σ τ)
    (hd : HasIndex (NX ∘L PX) k) :
    HasIndex (((NL ∘L normalChart).prodMap (NR ∘L PR)).prod
        (((cut g V (m+2)).jump 0).prod ((cut g V (m+2)).jump 1))) k := by
  have hV := cut_exact (m := m+2) h.good h.source
  have hW := cut_exact (m := m) h.good h.source
  exact hd.of_quasi <| (h.tri.comp h'.tri).quasi hV hW (hV.low_two (by omega))
    (-ContinuousLinearMap.id ℝ E)
    (fun v => by change -(τ 0 (σ 0 v)) = v; rw [hστ.normal, neg_neg])
    (fun v => by change τ 0 (σ 0 (-v)) = v; rw [hστ.normal, neg_neg])

variable {I Z : Type}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Dirichlet index via Laplace Poisson lifts, converting jump
conditions into trace conditions at no cost in index. -/
theorem CompatibleOperators.dirichlet (h : CompatibleOperators g V W (m+1) σ PX normalChart PR)
    (h' : CompatibleOperators g W V m τ NX NL NR)
    (hστ : CliffordRelation σ τ)
    (hd : HasIndex (NX ∘L PX) k) :
    HasIndex (((NL ∘L normalChart).prodMap (NR ∘L PR)).prod
        ((V.left.boundaryTrace g.leftTube (m+2)).prodMap (V.right.boundaryTrace g.rightTube (m+2)))) k := by
  obtain ⟨pL, hLt, hLn, hLc⟩ := poisson_two (r := 1) h.good.regular_leftTube
    (by simp [g.leftTube_side]) (by simp [g.leftTube_side])
    h.source.left h.target.left h.left h'.left hστ
  obtain ⟨pR, hRt, hRn, hRc⟩ := poisson_two (r := -1) h.good.regular_rightTube
    (by simp [g.rightTube_side]) (by simp [g.rightTube_side])
    h.source.right h.target.right h.right h'.right hστ
  refine HasIndex.dirichlet (h.two_jump h' hστ hd) (muDrop (m+1)) hLc hRc hLt hRt ?_ ?_
  · exact fun x => (hLn x).trans (one_smul ℝ _)
  · exact fun x => (hRn x).trans (neg_one_smul ℝ _)

omit [CompleteSpace I] in
private theorem right_sign {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i b : G →L[ℝ] G) (a : I →L[ℝ] G)
    (h : IsCompactOperator ((i - b) ∘L a)) :
    IsCompactOperator (((-1:ℝ) • i + b) ∘L a) := by
  rw [neg_one_smul, add_comm, ← sub_eq_add_neg, ← neg_sub, ContinuousLinearMap.neg_comp]
  exact h.neg

/-- Transmission index via Dirac Poisson lifts. Convert jump condition
to the given boundary condition. -/
theorem CompatibleOperators.transmission (h : CompatibleOperators g V W m σ DX DL DR)
    (hστ : CliffordRelation σ τ) (hτσ : CliffordRelation τ σ)
    (hd : HasIndex DX k)
    (B : Trace (m+1) E × Trace (m+1) E →L[ℝ] Z)
    (aL aR : I →L[ℝ] Trace (m+1) E)
    (principal :
      let σhat := bhat (fun i => (-τ 0) ∘L σ i.succ) (m+1)
      let ident := ContinuousLinearMap.id ℝ (Trace (m+1) E)
      IsCompactOperator ((ident + σhat) ∘L aL) ∧
      IsCompactOperator ((ident - σhat) ∘L aR))
    {j b : ℤ}
    (hj : HasIndex (aL - aR) j) (hb : HasIndex (B ∘L aL.prod aR) b) :
    HasIndex ((DL.prodMap DR).prod
        (B ∘L (V.left.boundaryTrace g.leftTube (m+1)).prodMap (V.right.boundaryTrace g.rightTube (m+1))))
      (k + b - j) := by
  let β (i : Fin 3) := (-τ 0) ∘L σ i.succ
  have hβ (i : Fin 3) (v) : σ 0 (β i v) = σ i.succ v := by
    change σ 0 (-(τ 0 (σ i.succ v))) = _
    rw [map_neg, hτσ.normal, neg_neg]
  obtain ⟨pL, hLt, hLc⟩ := poisson_one (r := 1) h.good.regular_leftTube
    (by simp [g.leftTube_side]) (by simp [g.leftTube_side])
    h.source.left h.target.left h.left hβ aL (by rw [one_smul]; exact principal.1)
  obtain ⟨pR, hRt, hRc⟩ := poisson_one (r := -1) h.good.regular_rightTube
    (by simp [g.rightTube_side]) (by simp [g.rightTube_side])
    h.source.right h.target.right h.right hβ aR (right_sign _ _ _ principal.2)
  exact HasIndex.transmission (p := pL ∘L aL) (p' := pR ∘L aR)
    (h.one_jump hστ hτσ hd) hLc hRc
    (fun i => hLt (aL i)) (fun i => hRt (aR i)) hj hb

end Yamabe.Boundary.Transmission

end

end

end OAI
