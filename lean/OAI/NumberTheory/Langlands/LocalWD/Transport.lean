module

import OAI.NumberTheory.Langlands.LocalWD.FrameOps
public import OAI.NumberTheory.Langlands.CrisChangeAPI
public import OAI.NumberTheory.Langlands.LocalWD.P.Comparison

/-!
# Transport of potential period isomorphisms to WD realizations

We do not require the period matrix to come from a rational map.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD
open Module Filter

variable {k G W S : Type} [Field k] [CommRing S] [Algebra k S]
variable [Group G] [Group W] [CharZero k] [TopologicalSpace W] [WeilDegree W]
  {C : Comparison k G W S}
  {X X' : FRep k G} {D D' : WD k W}

private theorem mat_bijective {f : D →ₗ[k] D'}
    (F : C.Frame X D) (F' : C.Frame X' D') (h : MatInv (mat C.L F.c F'.c f)) :
    Function.Bijective f := by
  have hdim : finrank k D = finrank k D' := by
    rw [finrank_eq_card_basis F.c, finrank_eq_card_basis F'.c, h.card_eq]
  have hr : finrank k (LinearMap.range f) = finrank k D' := by
    rw [← mat_rank (R := C.L) (b := F.c) (c := F'.c)]
    have := h.rank_mul (1 : Matrix F'.n F'.n C.L)
    rw [Matrix.one_mul, Matrix.rank_one] at this
    rwa [finrank_eq_card_basis F'.c]
  have hs := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

/-- A horizontal period isomorphism which is potentially invariant transports to
an isomorphism preserving monodromy. It also transports the Weil action of elements
respecting it. -/
theorem Comparison.Frame.transport (F : C.Frame X D) (F' : C.Frame X' D')
    (U : Matrix F'.m F.m S) (hu : MatInv U) (hd : U.map C.d = 0)
    (ht : ∀ᶠ j in C.small, mat S F'.b F'.b (X'.ρ (C.τ j)) * U.map (C.t j) =
      U * mat S F.b F.b (X.ρ (C.τ j))) :
    ∃ e : D ≃ₗ[k] D', (∀ v, e (D.N v) = D'.N (e v)) ∧
      ∀ w, mat S F'.b F'.b (X'.ρ (C.π w)) * U.map (C.s w) =
        U * mat S F.b F.b (X.ρ (C.π w)) →
        ∀ v, e (D.r.ρ w v) = D'.r.ρ w (e v) := by
  let T := F'.inv.inv * (U * F.Y)
  have he : F'.Y * T = U * F.Y := by
    unfold T
    rw [← Matrix.mul_assoc, F'.inv.mul_inv, Matrix.one_mul]
  have hT : MatInv T := F'.inv.symm.mul (hu.mul F.inv)
  have hm (s : S →ₐ[k] S) :
      F'.Y.map s * T.map s = U.map s * F.Y.map s := by
    rw [← Matrix.map_mul, he, Matrix.map_mul]
  have ht' : ∀ᶠ j in C.small, T.map (C.t j) = T := by
    filter_upwards [ht, F.smooth, F'.smooth] with j hj h h'
    apply F'.inv.cancel_left
    rw [he, ← h', Matrix.mul_assoc, hm, ← Matrix.mul_assoc, hj, Matrix.mul_assoc, h]
  have rig (i j) := C.rigidity (T i j) (ht'.mono fun _ h => congrArg (fun A => A i j) h)
  obtain ⟨f, hf⟩ := exists_mat (b := F.c) (c := F'.c) (T.map C.eps)
    (fun i j => (rig i j).2.2)
  have bij : Function.Bijective f := mat_bijective F F' (by rw [hf]; exact hT.map C.eps)
  have descend (a : Module.End k D) (b : Module.End k D')
      (h : T * mat S F.c F.c a = mat S F'.c F'.c b * T) :
      ∀ v, f (a v) = b (f v) := by
    have : f ∘ₗ a = b ∘ₗ f := by
      apply mat_injective (R := C.L) (b := F.c) (c := F'.c)
      rw [mat_comp F.c, mat_comp F'.c, hf, ← map_mat C.eps a, ← map_mat C.eps b,
        ← Matrix.map_mul, h, Matrix.map_mul]
    intro v
    exact DFunLike.congr_fun this v
  refine ⟨.ofBijective f bij, descend _ _ ?_, fun w hw => descend _ _ ?_⟩
  · have hdt : T.map C.d = 0 := Matrix.ext fun i j => (rig i j).1
    have h := congrArg (·.map C.d) he
    rw [deriv_mul, hdt, Matrix.mul_zero, add_zero, F'.mono, deriv_mul,
      hd, Matrix.zero_mul, zero_add, F.mono] at h
    apply F'.inv.cancel_left
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  · have hs : T.map (C.s w) = T := Matrix.ext fun i j => (rig i j).2.1 _
    have hx := hm (C.s w)
    rw [hs] at hx
    apply F'.inv.cancel_left
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, ← F.weil, ← Matrix.mul_assoc,
      ← hw, Matrix.mul_assoc, ← hx, ← Matrix.mul_assoc, F'.weil, Matrix.mul_assoc]

end OAI.NumberTheory.Langlands.LocalWD

namespace OAI.NumberTheory.Langlands.LocalWD
open Module Filter Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [LocalWDData]
  {X Y : FRep (QpBar p) (AbsGal K)} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "k" => QpBar p

variable {S : Type} [CommRing S] [Algebra (QpBar p) S]
  {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}

omit [LocalWDData] [Algebra (QpBar p) S] in
private theorem of_unit {A : Matrix ι ι S} (h : IsUnit A) : MatInv A := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a.mul_inv, a.inv_mul⟩

private theorem change_matrix
    (F : C.Frame X X.localWD) (G : C.Frame Y Y.localWD)
    (hτ : Tendsto C.τ C.small (𝓝 1))
    (hπ : ∀ w, C.π w = LocalWeil.toGalois K w)
    {H : Set (AbsGal K)} (hH : H ∈ 𝓝 1)
    (b : Basis ι k X) (c : Basis ι k Y)
    (U : Matrix ι ι k) (hu : IsUnit U)
    (hg : ∀ g ∈ H,
      LinearMap.toMatrix c c (Y.ρ g) * U = U * LinearMap.toMatrix b b (X.ρ g)) :
    IsomorphicOn X.localWD Y.localWD H := by
  let M := U.map (algebraMap k S)
  have hM (g) (h : g ∈ H) (s : S →ₐ[k] S) :
      mat S c c (Y.ρ g) * M.map s = M * mat S b b (X.ρ g) := by
    rw [show M.map s = M by exact Matrix.ext fun _ _ => s.commutes _]
    change (LinearMap.toMatrix _ _ _).map _ * U.map _ = U.map _ * (LinearMap.toMatrix _ _ _).map _
    rw [← Matrix.map_mul, hg g h, Matrix.map_mul]
  have hd : M.map C.d = 0 := Matrix.ext fun _ _ => C.d.map_algebraMap _
  obtain ⟨e, he, hw⟩ := (F.rebase b F.c).transport (G.rebase c G.c) M
    ((of_unit hu).map _) hd ((hτ.eventually (eventually_mem_set.mpr hH)).mono
      (fun _ h => hM _ h _))
  exact ⟨e, he, fun w h => hw w (hM _ (by rwa [hπ]) _)⟩

variable [PeriodRings] [PeriodRingModel]
open scoped TensorProduct

namespace P

private def incl (p : ℕ) [Fact p.Prime] : BCris p →ₐ[ℚ_[p]] A p :=
  Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom _ _ (BSt p))

omit [LocalWDData]

private theorem gal_incl (g : Gp p) (x : BCris p) :
    gal p g (incl p x) = incl p (g • x) := by
  simp [gal, incl, BSt.smul_cris]

private theorem ws_incl (j : ClosureHom ℚ_[p] K) (w : LocalWeil K) (x : BCris p)
    (hx : BCris.phi p x = x) :
    ws j w (incl p x) = incl p ((j.galMap (LocalWeil.toGalois K w)) • x) := by
  have h : phi p (incl p x) = incl p x := by simp [phi, incl, BSt.phi_cris, hx]
  have hn (n : ℤ) : (phi p ^ n) (incl p x) = incl p x := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, h, ih]
    | pred n ih =>
      apply (phi p).injective
      rw [h, ← AlgEquiv.mul_apply]
      simpa [← zpow_add_one, ← zpow_one_add] using ih
  rw [ws, AlgEquiv.mul_apply, hn, gal_incl]

omit [PeriodRingModel] [LocalFld K] [IsUltrametricDist K] in
private theorem map_mat_incl (b : Basis ι k X) (f : Module.End k X)
    {N : Matrix ι ι ℚ_[p]} (h : LinearMap.toMatrix b b f = N.map (algebraMap _ k)) :
    mat (A p) b b f = (N.map (algebraMap _ (BCris p))).map (incl p) := by
  change (LinearMap.toMatrix b b f).map _ = _
  rw [h]
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

private theorem d_incl (x : BCris p) : d p (incl p x) = 0 := by
  change (BSt.N p).baseChange k (_ ⊗ₜ _) = _
  simp [BSt.N_cris]

end P

/-- Change criterion from comparisons. -/
theorem changeAt
    (hf : Nonempty (C.Frame X X.localWD))
    (hg' : Nonempty (C.Frame Y Y.localWD))
    (hτ : Tendsto C.τ C.small (𝓝 1))
    (hπ : ∀ w, C.π w = LocalWeil.toGalois K w)
    (hp : ∀ j : ClosureHom ℚ_[p] K, Isometry j.base →
      ∃ hr : P.Rigid j,
        Nonempty ((P.comparison j hr).Frame X X.localWD) ∧
        Nonempty ((P.comparison j hr).Frame Y Y.localWD)) : LocalWDChangeAt X Y where
  of_matrix := change_matrix hf.some hg'.some hτ hπ
  of_cris j hj {ι _ _ H} hH b c U hu hφ hg := by
    let M := U.map (P.incl p)
    have hM (g) (h : g ∈ H) (s : P.A p →ₐ[k] P.A p)
        (hs : ∀ x : BCris p, BCris.phi p x = x →
          s (P.incl p x) = P.incl p (j.galMap g • x)) :
        mat (P.A p) c c (Y.ρ g) * M.map s = M * mat (P.A p) b b (X.ρ g) := by
      have he : M.map s = (U.map (j.galMap g • ·)).map (P.incl p) :=
        Matrix.ext fun i l => hs _ (congrArg (fun A => A i l) hφ)
      obtain ⟨A, B, h₁, h₂, h₃⟩ := hg g h
      rw [he, P.map_mat_incl _ _ h₂, P.map_mat_incl _ _ h₁,
        ← Matrix.map_mul, h₃, Matrix.map_mul]
    have hd : M.map (P.d p) = 0 := Matrix.ext fun _ _ => P.d_incl _
    obtain ⟨hr, ⟨F⟩, ⟨G⟩⟩ := hp j hj
    obtain ⟨e, he, hw⟩ := (F.rebase b F.c).transport (G.rebase c G.c) M
      ((of_unit hu).map _) hd
      ((eventually_mem_set.mpr hH).mono (fun g h => hM g h _ (fun _ _ => P.gal_incl ..)))
    exact ⟨e, he, fun w h => hw w (hM _ h _ (P.ws_incl j w))⟩

end OAI.NumberTheory.Langlands.LocalWD
