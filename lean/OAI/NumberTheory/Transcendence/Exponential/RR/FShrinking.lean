module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FParallel

/-!
# Restriction to a smaller curve

We reduce the general F1 to the case of an affine curve presented
as a finite étale cover of an open line, by deleting finitely many
points. In particular the required sensitivity inequalities still
hold: though loops above the generators need not generate the new
group, we can also test loops going to identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open TensorProduct

variable {k A B : Type} [Field k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- A square of principal opens in finite étale covers. -/
structure Restricts (s : A) (Y : FinEt k A) (Z : FinEt k B)
    [Algebra Y Z] : Prop where
  away : IsLocalization.Away (algebraMap A Y s) Z
  square (x : A) :
    algebraMap Y Z (algebraMap A Y x) = algebraMap B Z (algebraMap A B x)

namespace Restricts

lemma exists_restriction (Y : FinEt k A) (s : A) [IsLocalization.Away s B] :
    ∃ (Z : FinEt k B) (_ : Algebra Y Z), IsScalarTower k Y Z ∧ Restricts s Y Z := by
  let : Algebra Y (B ⊗[A] Y) := Algebra.TensorProduct.rightAlgebra
  let Z : FinEt k B := { carrier := B ⊗[A] Y }
  have h (x : A) : algebraMap Y (B ⊗[A] Y) (algebraMap A Y x) =
      algebraMap B (B ⊗[A] Y) (algebraMap A B x) := by
    change 1 ⊗ₜ[A] algebraMap A Y x = algebraMap A B x ⊗ₜ[A] 1
    simpa [Algebra.smul_def] using (TensorProduct.smul_tmul (R := A) x (1 : B) (1 : Y)).symm
  let : IsScalarTower k Y (B ⊗[A] Y) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k A Y, h,
        ← IsScalarTower.algebraMap_apply k A B,
        ← IsScalarTower.algebraMap_apply k B]
  exact ⟨Z, inferInstanceAs (Algebra Y (B ⊗[A] Y)),
    inferInstanceAs (IsScalarTower k Y (B ⊗[A] Y)),
    inferInstanceAs (IsLocalization.Away _ (B ⊗[A] Y)), h⟩

variable {Y : FinEt k A} {Z : FinEt k B} [Algebra Y Z] [IsScalarTower k Y Z]
  {s : A} (r : Restricts s Y Z) [IsLocalization.Away s B]

section
variable {Ω : Type} [Field Ω] {σ : k →+* Ω}

include r

omit [IsLocalization.Away s B] in
lemma commute (x : Sol σ Z) :
    (x.restrict Y).restrict A = (x.restrict B).restrict A := by
  ext
  simp [r.square]

def down (x : Sol σ B) : Over Z x ≃ Over Y (x.restrict A) :=
  Equiv.ofBijective
    (fun p => ⟨p.val.restrict Y, by rw [r.commute, p.property]⟩)
    (by
      have := r.away
      constructor
      · intro p q h
        exact Subtype.ext (Sol.restrict_injective (.powers (algebraMap A Y s)) (congrArg Subtype.val h))
      · intro p
        obtain ⟨q,hq⟩ : p.val ∈ Set.range (Sol.restrict Y (B := Z)) := by
          rw [Sol.range_restrict_away (algebraMap A Y s)]
          change IsUnit ((p.val.restrict A) s)
          rw [p.property]
          exact Sol.restrict_isUnit ..
        refine ⟨⟨q, Sol.restrict_injective (.powers s) ?_⟩, Subtype.ext hq⟩
        rw [← r.commute, hq, p.property])

end

include r in
lemma geo [SmoothCurve k A] [SmoothCurve k B] [CurveTopo] [CurveConn]
    {σ : k →+* ℂ} (h : (Set.range (Sol.restrict A (B := B) (ι := σ)))ᶜ.Finite)
    (g : GeoConn k Y) : GeoConn k Z := by
  have := r.away
  have := SmoothCurve.of_etale k A Y
  have := SmoothCurve.of_etale k B Z
  refine (CurveConn.iff_connected Z σ).mpr ?_
  refine (CurveTopo.finite (Sol.restrictC Y)
    (Sol.isOpenEmbedding_restrict_away Z (algebraMap A Y s)) ?_).2.1.mpr (g.connected σ)
  rw [Sol.range_restrict_away s] at h
  rw [Sol.coe_restrictC, Sol.range_restrict_away (algebraMap A Y s)]
  exact h.preimage' (f := Sol.restrict A (B := Y)) (fun x _ => Sol.finite_restrictFiber Y x)

variable [Algebra k qbar] (b : Point k B)

def downSheet : Sheet Z b ≃ Sheet Y (b.restrict A) := r.down _

omit [IsScalarTower k A B] in
private lemma split_le (y : Point k A) (K : Subfield qbar) :
    split Y {y} ≤ K ↔
    Set.range (algebraMap k qbar) ∪ {z | z^2 = -1} ⊆ (K : Set qbar) ∧
    ∀ (p : Sheet Y y) (a : Y), p.val a ∈ K := by
  rw [split, Subfield.closure_le, Set.union_subset_iff]
  simp [Set.iUnion_subset_iff, Set.range_subset_iff]

include r in
lemma split_eq : split Z {b} = split Y {b.restrict A} := by
  apply eq_of_forall_ge_iff
  intro K
  rw [split_le, split_le]
  refine and_congr_right fun _ => ⟨fun h p y => ?_, fun h p z => ?_⟩
  · obtain ⟨q,rfl⟩ := (r.downSheet b).surjective p
    exact h q (algebraMap Y Z y)
  · have := r.away
    obtain ⟨⟨y,d⟩,e⟩ := IsLocalization.surj (.powers (algebraMap A Y s)) z
    have d₀ := ((IsLocalization.map_units Z d).map p.val).ne_zero
    rw [show p.val z = p.val (algebraMap Y Z y) / p.val (algebraMap Y Z d) by
      rw [eq_div_iff d₀, ← map_mul, e]]
    exact K.div_mem (h (r.downSheet b p) y) (h (r.downSheet b p) d)

include r in
lemma galois (h : GaloisCover Y (b.restrict A)) (g : GeoConn k Z) :
    GaloisCover Z b where
  point := h.point.map (r.down b).symm
  geo := g
  deck p q := by
    have := r.away
    obtain ⟨d,fix,acts⟩ := h.deck (r.downSheet b p) (r.downSheet b q)
    -- Localize d.
    let f := Algebra.TensorProduct.map (.id qbar qbar) (IsScalarTower.toAlgHom k Y Z)
    let := f.toRingHom.toAlgebra
    have : IsScalarTower qbar (qbar ⊗[k] Y) (qbar ⊗[k] Z) :=
      .of_algebraMap_eq fun x => (f.commutes x).symm
    have fm (c : qbar) (y : Y) :
        f (c ⊗ₜ[k] y) = c ⊗ₜ[k] algebraMap Y Z y := Algebra.TensorProduct.map_tmul ..
    let M := Submonoid.powers ((1 : qbar) ⊗ₜ[k] algebraMap A Y s)
    have : IsLocalization M (qbar ⊗[k] Z) := by
      simpa only [M, Submonoid.map_powers, Algebra.TensorProduct.includeRight_apply] using
        IsLocalization.tensorProduct_tensorProduct_right k qbar (.powers (algebraMap A Y s)) Z
          (RingHom.ext fun y => fm 1 y)
    have hM : M.map d = M := by simp [M, fix]
    let D := IsLocalization.algEquivOfAlgEquiv (qbar ⊗[k] Z) (qbar ⊗[k] Z) d hM
    have Df (x) : D (f x) = f (d x) := IsLocalization.algEquivOfAlgEquiv_eq hM x
    let i : Z →+* qbar ⊗[k] Z := Algebra.TensorProduct.includeRight.toRingHom
    refine ⟨D, ?_, ?_⟩
    · let j := i.comp (algebraMap B Z)
      suffices D.toAlgHom.toRingHom.comp j = j by exact DFunLike.congr_fun this
      refine IsLocalization.ringHom_ext (.powers s) (RingHom.ext fun x => ?_)
      change D (1 ⊗ₜ[k] (algebraMap B Z (algebraMap A B x))) =
        1 ⊗ₜ[k] (algebraMap B Z (algebraMap A B x))
      rw [← r.square, ← fm, Df, fix]
    · let t := Sol.extendTensor (σ := RingHom.id qbar) p.val
      have tf (x) : t (f x) = Sol.extendTensor (σ := RingHom.id qbar) (r.downSheet b p).val x := by
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp [hx, hy]
        | tmul => unfold t; rw [fm, Sol.extendTensor_tmul, Sol.extendTensor_tmul]; rfl
      suffices (t.comp D.toAlgHom).toRingHom.comp i = q.val.toRingHom by
        exact DFunLike.congr_fun this
      refine IsLocalization.ringHom_ext (.powers (algebraMap A Y s)) (RingHom.ext fun y => ?_)
      change t (D (1 ⊗ₜ[k] algebraMap Y Z y)) = q.val (algebraMap Y Z y)
      rw [← fm, Df, tf]
      exact acts y

end Restricts

/-- Restrict endpoints of loops. -/
def downLoop (A : Type) [CommRing A] [Algebra k A] [Algebra A B] [IsScalarTower k A B]
    (b : Point k B) (σ : k →+* ℂ) : Loops b σ →* Loops (b.restrict A) σ :=
  FundamentalGroup.map (Sol.restrictC A) _

namespace Tests

lemma generate {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (s : Set H) (hs : Subgroup.closure s = ⊤) :
    Subgroup.closure (f ⁻¹' insert 1 s) = ⊤ := by
  have h : f.ker ≤ Subgroup.closure (f ⁻¹' insert 1 s) :=
    fun _ hx => Subgroup.subset_closure (Set.mem_preimage.mpr (Or.inl hx))
  have k : (Subgroup.closure (f ⁻¹' insert 1 s)).map f = ⊤ := by
    rw [eq_top_iff, ← hs, Subgroup.closure_le]
    intro x hx
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y, Subgroup.subset_closure (Set.mem_preimage.mpr (Or.inr hx)), rfl⟩
  rw [← Subgroup.comap_map_eq_self h, k, Subgroup.comap_top]

/-- Test on the preimage of the generators plus kernel loops. -/
def up {b : Point k B} (g : Tests (b.restrict A))
    (hs : ∀ σ, Function.Surjective (downLoop A b σ)) : Tests b where
  loops σ := downLoop A b σ ⁻¹' insert 1 (g.loops σ)
  generates σ := generate _ (hs _) _ (g.generates σ)

end Tests

namespace Restricts

variable {Y : FinEt k A} {Z : FinEt k B} [Algebra Y Z] [IsScalarTower k Y Z]
  {s : A} (r : Restricts s Y Z) [IsLocalization.Away s B]
  [Algebra k qbar] {α I D : Type} {b : Point k B} {σ : k →+* ℂ}
  (e : D ≃ Sheet Y (b.restrict A)) (v : Sol σ qbar)

def upSheet := e.trans (r.downSheet b).symm

lemma sheets_eq (γ : Loops b σ) :
    sheets (r.upSheet e) v γ = sheets e v (downLoop A b σ γ) := by
  classical
  have d (i : D) :
      conjugate v (e i) = r.down _ (conjugate v (r.upSheet e i)) := by
    rw [show e i = r.downSheet b (r.upSheet e i) from
      ((r.downSheet b).apply_symm_apply (e i)).symm]
    rfl
  have a (p) : (Y.proj_finCovering σ).covering.monodromy (downLoop A b σ γ) (r.down _ p) =
      r.down _ ((Z.proj_finCovering σ).covering.monodromy γ p) :=
    Covering.monodromy_natural (Z.proj_finCovering σ).covering (Y.proj_finCovering σ).covering
      (Sol.restrictC A) (Sol.continuous_restrict Y) r.commute γ p
  ext i j
  simp only [sheets, of_apply]
  refine if_congr ?_ rfl rfl
  rw [d i, d j, a]
  exact (r.down _).injective.eq_iff.symm

variable [Fintype α] [Fintype I] [DecidableEq I] [SmoothCurve k A] [SmoothCurve k B] [CurveTopo]
  (ω : α → Ω[A⁄k]) {M : α → Matrix I I k} {n : ℕ}

lemma monodromy_eq (h : Stops M n) (γ : Loops b σ) :
    monodromy (omegaMap (IsScalarTower.toAlgHom k A B) ∘ ω) M (r.upSheet e) v γ =
    monodromy ω M e v (downLoop A b σ γ) := by
  have : IsAnalyticCurve (Sol σ A) := analyticCurve
  have : IsAnalyticCurve (Sol σ B) := analyticCurve
  rw [monodromy, monodromy, r.sheets_eq, ← h.parallel_restrict]
  rfl

lemma descend [Fintype D] [NumberField k] (g : Tests (b.restrict A))
    (hs : ∀ σ, Function.Surjective (downLoop A b σ)) (γ : Loops b σ) (h : Stops M n)
    {P : ℝ} {c L : ℕ} {H : Gate (D × I) L qbar}
    (ok : Conclusion (omegaMap (IsScalarTower.toAlgHom k A B) ∘ ω)
      (g.up hs) γ v M (r.upSheet e) P n c H) :
    Conclusion ω g (downLoop A b σ γ) v M e P n c H where
  field := by rw [← r.split_eq]; exact ok.field
  instruction := by rw [← r.split_eq, ← r.monodromy_eq _ _ _ h]; exact ok.instruction
  sensitivity {σ'} v' W J _ _ _ _ C τ hC hτ pass := by
    classical
    refine ok.sensitivity v' W J C τ hC hτ (fun δ hδ => ?_)
    rw [r.monodromy_eq _ _ _ h, r.sheets_eq]
    rcases hδ with hδ | hδ
    · have : IsAnalyticCurve (Sol σ' A) := analyticCurve
      rw [hδ, h.monodromy_one, sheets_one, one_kronecker_one,
        one_kronecker_one, Matrix.mul_one, C.mat_inv, sub_self, rank_zero, Nat.cast_zero]
      positivity
    · exact pass _ hδ

end Restricts

open Filter

/-- Intermediate, specializing the base curve to a cover. -/
def OnCover : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (l : Line k) (A : Cover l) (_ : GeoConn k A) (a : Point k A)
    (α : Type) [Fintype α] (ω : α → Ω[A⁄k])
    (σ : k →+* ℂ) (γ₀ : Loops a σ)
    (g : Tests a),
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ P : ℝ in atTop,
  ∀ (Y : FinEt k A) (_ : GaloisCover Y a)
    (D I : Type) [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    (M : α → Matrix I I k) (r : ℕ) (_ : Allowed D M r (P^δ))
    (e : D ≃ Sheet Y a)
    (v : Sol σ qbar)
    (L : ℕ) (_ : P ≤ L),
  ∃ H : Gate (D × I) L qbar, Conclusion ω g γ₀ v M e P r c H

theorem General.assemblyStep [Shrinking] [CurveTopo] [CurveConn]
    (coverCase : OnCover) : General := by
  classical
  intro k _ _ _ A _ _ _ geo a α _ ω σ γ₀ g
  obtain ⟨p,hp⟩ := Shrinking.rational {a}
  obtain ⟨b,rfl⟩ : a ∈ Set.range (Sol.restrict A (B := p.B)) := by
    rw [Sol.range_restrict_away p.s]
    exact (p.ne_zero_of_z (hp a (by simp))).isUnit
  have hs (τ) : Function.Surjective (downLoop A b τ) := p.surjective_path τ _ _
  obtain ⟨γ,rfl⟩ := hs σ γ₀
  obtain ⟨c,δ,hδ,H⟩ := coverCase k p.L p.B ((p.geoConn_iff σ).mpr geo) b α
    (omegaMap (IsScalarTower.toAlgHom k A p.B) ∘ ω) σ γ (g.up hs)
  refine ⟨c,δ,hδ,?_⟩
  filter_upwards [H] with P h
  intro Y gal D I _ _ _ _ M n allowed e v L hL
  obtain ⟨Z,_,_,r⟩ := Restricts.exists_restriction (B := p.B) Y p.s
  obtain ⟨G,ok⟩ := h Z (r.galois b gal (r.geo (p.finite_compl σ) gal.geo))
    D I M n allowed (r.upSheet e) v L hL
  exact ⟨G, r.descend e v ω g hs γ allowed.stops ok⟩

end OAI.NumberTheory.Transcendence.Exponential.RR.F
