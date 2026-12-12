module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoordsExp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lambda

/-!
# Exponentials in extensions

Basic comparison mechanisms for vector extensions and 1-motives.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable [ExpTheory] {S : Scheme.{0}} {G H K : AGp S} {s : S.pt ℂ}

namespace Extension
variable {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p)

include h

lemma inj_dZ (s : S.pt ℂ) : Function.Injective (i.dZ s) :=
  fun _ _ e => Subtype.ext (h.inj_d s (congrArg Subtype.val e))

lemma inj_dQ (s : S.pt ℂ) : Function.Injective (i.dQ s) :=
  fun _ _ e => Subtype.ext (h.inj_d s (congrArg Subtype.val e))

lemma exact_dZ (s : S.pt ℂ) : Function.Exact (i.dZ s) (p.dZ s) := by
  rintro ⟨v,hv⟩
  constructor
  · intro e
    obtain ⟨w,rfl⟩ := (h.exact_d s v).mp (congrArg Subtype.val e)
    exact ⟨⟨w, (d_mem_lattice_iff i (h.inj s) w).mp hv⟩,rfl⟩
  · rintro ⟨w,e⟩
    rw [← e]
    exact Subtype.ext (h.zero_d w.val)

lemma exact_dQ (s : S.pt ℂ) : Function.Exact (i.dQ s) (p.dQ s) := by
  rintro ⟨v,hv⟩
  constructor
  · intro e
    obtain ⟨w,rfl⟩ := (h.exact_d s v).mp (congrArg Subtype.val e)
    exact ⟨⟨w, (d_mem_latticeQ_iff i (h.inj s) w).mp hv⟩,rfl⟩
  · rintro ⟨w,e⟩
    rw [← e]
    exact Subtype.ext (h.zero_d w.val)

/-- Lift a logarithm through an extension. -/
lemma exists_lie_lift (hG : Function.Surjective (G.exp s)) (x : H.pt s) (v : K.Lie s)
    (hv : K.exp s v = p.pt s x) :
    ∃ w, p.d s w = v ∧ H.exp s w = x := by
  obtain ⟨w,rfl⟩ := h.surj_d s v
  obtain ⟨y,hy⟩ := (h.exact s (x - H.exp s w)).mp (by simp [hv])
  obtain ⟨u,rfl⟩ := hG y
  rw [pt_exp] at hy
  exact ⟨i.d s u + w, by simp [h.zero_d], by simp [hy]⟩

lemma lie_lift_unique (hG : Function.Injective (G.exp s)) {w w' : H.Lie s}
    (h₁ : p.d s w = p.d s w') (h₂ : H.exp s w = H.exp s w') : w = w' := by
  obtain ⟨v,hv⟩ := (h.exact_d s (w-w')).mp (by simp [h₁])
  have : v = 0 := hG (h.inj s (by simp [hv,h₂]))
  exact sub_eq_zero.mp (by rw [← hv, this, map_zero])

lemma exp_surjective (hG : Function.Surjective (G.exp s))
    (hK : Function.Surjective (K.exp s)) :
    Function.Surjective (H.exp s) := by
  intro x
  obtain ⟨v,hv⟩ := hK (p.pt s x)
  obtain ⟨w,-,hw⟩ := h.exists_lie_lift hG x v hv
  exact ⟨w,hw⟩

lemma surj_dZ (hG : Function.Surjective (G.exp s)) : Function.Surjective (p.dZ s) := by
  intro v
  obtain ⟨w,hv,hw⟩ := h.exists_lie_lift hG 0 v.val (by simp)
  exact ⟨⟨w, hw⟩,Subtype.ext hv⟩

lemma surj_dQ (hG : Function.Surjective (G.exp s)) : Function.Surjective (p.dQ s) := by
  intro v
  obtain ⟨n,hn,e⟩ := mem_latticeQ.mp v.property
  obtain ⟨w,hw⟩ := h.surj_dZ hG ⟨_,e⟩
  refine ⟨(n : ℚ)⁻¹ • H.incQ s w, ?_⟩
  rw [map_smul, dQ_incQ, hw]
  change (n : ℚ)⁻¹ • n • v = v
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

lemma finrank_lattice (hG : Function.Surjective (G.exp s)) :
    Module.finrank ℤ (H.lattice s) =
    Module.finrank ℤ (G.lattice s) + Module.finrank ℤ (K.lattice s) := by
  simp only [← AGp.finrank_latticeQ]
  rw [← (p.dQ s).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (h.surj_dQ hG), finrank_top,
    (h.exact_dQ s).linearMap_ker_eq, LinearMap.finrank_range_of_inj (h.inj_dQ s), add_comm]

lemma span_lattice (hG : Function.Surjective (G.exp s))
    (hg : Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤)
    (hk : Submodule.span ℂ (K.lattice s : Set (K.Lie s)) = ⊤) :
    Submodule.span ℂ (H.lattice s : Set (H.Lie s)) = ⊤ := by
  let M := Submodule.span ℂ (H.lattice s : Set (H.Lie s))
  have h₁ : ⊤ ≤ M.comap (i.d s) := by
    rw [← hg, Submodule.span_le]
    intro v hv
    exact Submodule.subset_span (d_lattice i v hv)
  have h₂ : ⊤ ≤ M.map (p.d s) := by
    rw [← hk, Submodule.span_le]
    intro v hv
    obtain ⟨w,hw⟩ := h.surj_dZ hG ⟨v,hv⟩
    exact ⟨w,Submodule.subset_span w.property,congrArg Subtype.val hw⟩
  apply top_unique
  intro v _
  obtain ⟨w,hw,ew⟩ := h₂ (Submodule.mem_top (x := p.d s v))
  obtain ⟨u,hu⟩ := (h.exact_d s (v-w)).mp (by simp [ew])
  rw [← sub_add_cancel v w, ← hu]
  exact M.add_mem (h₁ (Submodule.mem_top (x := u))) hw

lemma balanced (hG : Function.Surjective (G.exp s))
    (hg : G.Balanced s) (hk : K.Balanced s) : H.Balanced s := by
  rw [balanced_iff, h.finrank s, h.finrank_lattice hG, hg.finrank, hk.finrank]
  exact ⟨rfl, h.span_lattice hG hg.span hk.span⟩

end Extension

namespace SemiData

variable (M : G.SemiData)

include M in
lemma exp_surjective (s : S.pt ℂ) : Function.Surjective (G.exp s) :=
  M.seq.exp_surjective (M.torus.exp_surjective s) (M.av.exp_surjective s)

lemma surj_dZ (s : S.pt ℂ) : Function.Surjective (M.p.dZ s) :=
  M.seq.surj_dZ (M.torus.exp_surjective s)

lemma surj_dQ (s : S.pt ℂ) : Function.Surjective (M.p.dQ s) :=
  M.seq.surj_dQ (M.torus.exp_surjective s)

include M in
lemma span_lattice (s : S.pt ℂ) : Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤ :=
  M.seq.span_lattice (M.torus.exp_surjective s) (M.torus.balanced s).span (M.av.span_lattice_complex s)

lemma finrank_lattice (s : S.pt ℂ) :
    Module.finrank ℤ (G.lattice s) =
    Module.finrank ℂ (G.Lie s) + Module.finrank ℂ (M.A.Lie s) := by
  rw [M.seq.finrank_lattice (M.torus.exp_surjective s), M.av.finrank_lattice,
    M.seq.finrank, (M.torus.balanced s).finrank, two_mul, add_assoc]

lemma dim_lattice {k : Type} [Field k] {A : AGp (Sp k)}
    (M : A.SemiData) (s : (Sp k).pt ℂ) :
    Module.finrank ℤ (A.lattice s) = A.dim + M.A.dim := by
  rw [M.finrank_lattice, finrank_lie_eq, finrank_lie_eq]

end SemiData

namespace VecExt

variable (E : G.VecExt)

lemma exp_surjective (hG : Function.Surjective (G.exp s)) : Function.Surjective (E.total.exp s) :=
  E.seq.exp_surjective (E.vector.exp_bijective s).2 hG

lemma lift_unique {v w : E.total.Lie s} (h₁ : E.p.d s v = E.p.d s w)
    (h₂ : E.total.exp s v = E.total.exp s w) : v = w :=
  E.seq.lie_lift_unique (E.vector.exp_bijective s).1 h₁ h₂

lemma exists_lift (x : E.total.pt s) (v : G.Lie s) (h : G.exp s v = E.p.pt s x) :
    ∃ w, E.p.d s w = v ∧ E.total.exp s w = x :=
  E.seq.exists_lie_lift (E.vector.exp_bijective s).2 x v h

lemma bijective_dZ (s : S.pt ℂ) : Function.Bijective (E.p.dZ s) :=
  ⟨fun _ _ h => Subtype.ext (E.lift_unique (congrArg Subtype.val h) (by simp)),
    E.seq.surj_dZ (E.vector.exp_bijective s).2⟩

lemma bijective_dQ (s : S.pt ℂ) : Function.Bijective (E.p.dQ s) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv => ?_,
    E.seq.surj_dQ (E.vector.exp_bijective s).2⟩
  obtain ⟨w,rfl⟩ := (E.seq.exact_dQ s v).mp hv
  have : w = 0 := Subtype.ext (by simpa [E.vector.latticeQ_eq] using w.property)
  rw [this,map_zero]

def liftZ (s : S.pt ℂ) : G.lattice s ≃ₗ[ℤ] E.total.lattice s :=
  (LinearEquiv.ofBijective _ (E.bijective_dZ s)).symm

lemma symm_liftZ (w : E.total.lattice s) : (E.liftZ s).symm w = E.p.dZ s w := rfl

@[simp] lemma dZ_liftZ (v : G.lattice s) : E.p.dZ s (E.liftZ s v) = v :=
  (E.liftZ s).symm_apply_apply v

@[simp] lemma d_liftZ (v : G.lattice s) : E.p.d s (E.liftZ s v) = v.val :=
  congrArg Subtype.val (E.dZ_liftZ v)

@[simp] lemma liftZ_dZ (w : E.total.lattice s) : E.liftZ s (E.p.dZ s w) = w :=
  (E.liftZ s).apply_symm_apply w

def liftQ (s : S.pt ℂ) : G.latticeQ s ≃ₗ[ℚ] E.total.latticeQ s :=
  (LinearEquiv.ofBijective _ (E.bijective_dQ s)).symm

lemma symm_liftQ (w : E.total.latticeQ s) : (E.liftQ s).symm w = E.p.dQ s w := rfl

@[simp] lemma dQ_liftQ (v : G.latticeQ s) : E.p.dQ s (E.liftQ s v) = v :=
  (E.liftQ s).symm_apply_apply v

@[simp] lemma d_liftQ (v : G.latticeQ s) : E.p.d s (E.liftQ s v) = v.val :=
  congrArg Subtype.val (E.dQ_liftQ v)

@[simp] lemma liftQ_dQ (w : E.total.latticeQ s) : E.liftQ s (E.p.dQ s w) = w :=
  (E.liftQ s).apply_symm_apply w

@[simp] lemma liftQ_incQ (v : G.lattice s) : E.liftQ s (G.incQ s v) = E.total.incQ s (E.liftZ s v) :=
  (E.bijective_dQ s).injective (by simp)

end VecExt
end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.OneMotive

open AGp

variable {k : Type} [Field k]

/-- Integral Betti lattice for a chosen complex place. -/
abbrev Lat (M : OneMotive k) (s : (Sp k).pt ℂ) := M.G.Lambda M.u s

/-- Rank of the Betti lattice. -/
def rank (M : OneMotive k) : ℕ :=
  M.G.dim + M.semi.A.dim + M.r

variable [ExpTheory]

instance free_lat (M : OneMotive k) (s : (Sp k).pt ℂ) : Module.Free ℤ (M.G.Lambda M.u s) :=
  Lambda.free _ _ _ (M.semi.exp_surjective s)

instance finite_lat (M : OneMotive k) (s : (Sp k).pt ℂ) : Module.Finite ℤ (M.G.Lambda M.u s) :=
  Lambda.finite _ _ _ (M.semi.exp_surjective s)

lemma finrank_lat (M : OneMotive k) (s : (Sp k).pt ℂ) :
    Module.finrank ℤ (M.Lat s) = M.rank := by
  obtain ⟨e,-⟩ := Lambda.exists_split _ M.u s (M.semi.exp_surjective s)
  rw [e.finrank_eq,Module.finrank_prod, M.semi.dim_lattice]
  simp [rank]

namespace VecExt

variable {M : OneMotive k} (E : M.VecExt) {s : (Sp k).pt ℂ}

lemma exp_surjective (s : (Sp k).pt ℂ) : Function.Surjective (E.total.exp s) :=
  E.toVecExt.exp_surjective (M.semi.exp_surjective s)

def projLat (s : (Sp k).pt ℂ) :
    E.total.Lambda E.u s →ₗ[ℤ] M.Lat s where
  toFun x := ⟨E.p.d s x.log, x.u, by rw [← pt_exp, x.exp_log, pt_ratMap, E.projects]⟩
  map_add' x y := Lambda.ext (by simp) rfl
  map_smul' n x := Lambda.ext (by simp) rfl

@[simp] lemma log_projLat (x : E.total.Lambda E.u s) :
    (E.projLat s x).log = E.p.d s x.log := rfl

@[simp] lemma u_projLat (x : E.total.Lambda E.u s) : (E.projLat s x).u = x.u := rfl

lemma bijective_projLat (s : (Sp k).pt ℂ) : Function.Bijective (E.projLat s) := by
  constructor
  · intro x y h
    have h₁ : x.u = y.u := by simpa only [u_projLat] using congrArg Lambda.u h
    exact Lambda.ext (E.toVecExt.lift_unique (by simpa only [log_projLat] using congrArg Lambda.log h) (by simp [h₁])) h₁
  · intro y
    obtain ⟨w,a,b⟩ := E.toVecExt.exists_lift (E.total.ratMap s (E.u y.u))
      y.log (by rw [y.exp_log, pt_ratMap, E.projects])
    exact ⟨⟨w,y.u,b⟩, Lambda.ext a rfl⟩

def liftLat (s : (Sp k).pt ℂ) : M.Lat s ≃ₗ[ℤ] E.total.Lambda E.u s :=
  (LinearEquiv.ofBijective _ (E.bijective_projLat s)).symm

def lift (s : (Sp k).pt ℂ) : M.Lat s →ₗ[ℤ] E.total.Lie s :=
  Lambda.logLinear _ _ _ ∘ₗ (E.liftLat s).toLinearMap

lemma symm_liftLat (x : E.total.Lambda E.u s) :
    (E.liftLat s).symm x = E.projLat s x := rfl

@[simp] lemma projLat_liftLat (x : M.Lat s) : E.projLat s (E.liftLat s x) = x :=
  (E.liftLat s).symm_apply_apply x

@[simp] lemma liftLat_projLat (x : E.total.Lambda E.u s) : E.liftLat s (E.projLat s x) = x :=
  (E.liftLat s).apply_symm_apply x

@[simp] lemma log_liftLat (x : M.Lat s) : (E.liftLat s x).log = E.lift s x := rfl

@[simp] lemma u_liftLat (x : M.Lat s) : (E.liftLat s x).u = x.u := by
  rw [← E.u_projLat, projLat_liftLat]

@[simp] lemma d_lift (x : M.Lat s) : E.p.d s (E.lift s x) = x.log := by
  rw [← log_liftLat, ← E.log_projLat, projLat_liftLat]

@[simp] lemma exp_lift (x : M.Lat s) :
    E.total.exp s (E.lift s x) = E.total.ratMap s (E.u x.u) := by
  rw [← log_liftLat, Lambda.exp_log, u_liftLat]

lemma eq_lift (x : M.Lat s) (w : E.total.Lie s) (hp : E.p.d s w = x.log)
    (he : E.total.exp s w = E.total.ratMap s (E.u x.u)) :
    w = E.lift s x :=
  E.toVecExt.lift_unique (hp.trans (E.d_lift x).symm) (he.trans (E.exp_lift x).symm)

@[simp] lemma lift_projLat (x : E.total.Lambda E.u s) :
    E.lift s (E.projLat s x) = x.log := by rw [← log_liftLat, liftLat_projLat]

@[simp] lemma lift_incl (v : M.G.lattice s) :
    E.lift s (Lambda.incl _ _ _ v) = E.toVecExt.liftZ s v :=
  (E.eq_lift _ _ (by simp) (by simp)).symm

instance free_lambda (s : (Sp k).pt ℂ) : Module.Free ℤ (E.total.Lambda E.u s) :=
  Module.Free.of_equiv (E.liftLat s)

instance finite_lambda (s : (Sp k).pt ℂ) : Module.Finite ℤ (E.total.Lambda E.u s) :=
  Module.Finite.equiv (E.liftLat s)

lemma finrank_lambda (s : (Sp k).pt ℂ) : Module.finrank ℤ (E.total.Lambda E.u s) = M.rank :=
  (E.liftLat s).finrank_eq.symm.trans (M.finrank_lat s)

/-- The relative comparison is an isomorphism. -/
def Balanced (s : (Sp k).pt ℂ) : Prop :=
  Function.Bijective (Lambda.comparison E.total E.u s)

omit [ExpTheory] in
lemma balanced_iff_log :
    E.Balanced s ↔ IsBaseChange ℂ (Lambda.logLinear E.total E.u s) :=
  (baseChange_iff_bijective _).symm

lemma range_lift :
    Set.range (E.lift s) = Set.range (Lambda.logLinear E.total E.u s) :=
  (E.liftLat s).surjective.range_comp (Lambda.logLinear E.total E.u s)

lemma balanced_iff_lift : E.Balanced s ↔ IsBaseChange ℂ (E.lift s) := by
  rw [balanced_iff_log, baseChange_iff_finrank_span, baseChange_iff_finrank_span, range_lift,
    E.finrank_lambda, M.finrank_lat]

lemma balanced_iff :
    E.Balanced s ↔ E.total.dim = M.rank ∧
      Submodule.span ℂ (Set.range (E.lift s)) = ⊤ := by
  rw [balanced_iff_lift, baseChange_iff_finrank_span, M.finrank_lat, finrank_lie_eq]

variable {E}

lemma Balanced.isBaseChange (h : E.Balanced s) : IsBaseChange ℂ (E.lift s) :=
  (balanced_iff_lift E).mp h

lemma Balanced.dim (h : E.Balanced s) : E.total.dim = M.rank :=
  ((balanced_iff E).mp h).1

lemma Balanced.span (h : E.Balanced s) : Submodule.span ℂ (Set.range (E.lift s)) = ⊤ :=
  ((balanced_iff E).mp h).2

end VecExt
end OAI.NumberTheory.Transcendence.OneMotive
