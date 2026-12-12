module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Dual-number description; differentials, products, extensions

The map from Lie to dual-number points is additive, with image the
kernel of reduction. Thus differentiation is additive in the map as
well; also, short exact sequences/equalizers on local-ring points give
the same for Lie algebras.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry DualNumber
open scoped DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}

/-- Base point on dual numbers. -/
abbrev thick (s : S.pt R) := s.map (algebraMap R R[ε])

lemma red_comp_thick : (red R).comp (algebraMap R _) = .id R :=
  RingHom.ext red_algebraMap

lemma thick_red (s : S.pt R) : (thick s).map (red R) = s := by
  rw [thick, s.map_map, red_comp_thick, s.map_id]

lemma thick_map (φ : R →+* R') (h : s.map φ = s') :
    (thick s).map (mapCoeff φ) = thick s' := by
  subst s'; simp [thick, mapCoeff_comp_algebraMap]

def liftDual (G : AGp S) (s : S.pt R) : G.pt s →+ G.pt (thick s) :=
  G.map (algebraMap R _) rfl

def redDual (G : AGp S) (s : S.pt R) : G.pt (thick s) →+ G.pt s :=
  G.map (red R) (thick_red _)

@[simp] lemma redDual_liftDual (x : G.pt s) :
    G.redDual s (G.liftDual s x) = x := by
  unfold redDual liftDual
  rw [map_map]
  simp [red_comp_thick]

lemma val_liftDual (x : G.pt s) :
    (G.liftDual s x).val = x.val.map (algebraMap R R[ε]) := rfl

lemma val_redDual (x : G.pt (thick s)) :
    (G.redDual s x).val = x.val.map (red R) := rfl

@[simp] lemma pt_liftDual (f : G ⟶ H) (x : G.pt s) :
    f.pt _ (G.liftDual s x) = H.liftDual s (f.pt _ x) :=
  f.naturality _ _ x

@[simp] lemma pt_redDual (f : G ⟶ H) (x : G.pt (thick s)) :
    f.pt _ (G.redDual s x) = H.redDual s (f.pt _ x) :=
  f.naturality _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Scaling ε. -/
def dualScale (r : R) : R[ε] →+* R[ε] where
  toFun x := ⟨x.fst, r * x.snd⟩
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact mul_add r x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change r * (x.fst * y.snd + x.snd * y.fst) =
        x.fst * (r * y.snd) + (r * x.snd) * y.fst
      ring
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp

@[simp] lemma dualScale_fst (r : R) (x : R[ε]) : (dualScale r x).fst = x.fst := rfl

@[simp] lemma dualScale_snd (r : R) (x : R[ε]) : (dualScale r x).snd = r * x.snd := rfl

lemma dualScale_comp (r : R) :
    (dualScale r).comp (algebraMap R _) = algebraMap R _ := by ext <;> simp

lemma thick_dualScale (s : S.pt R) (r : R) :
    (thick s).map (dualScale r) = thick s := by simp [thick, dualScale_comp]

variable [IsLocalRing R] [IsLocalRing R']

instance (r : R) : IsLocalHom (dualScale r) where
  map_nonunit x hx :=
    IsLocalHom.map_nonunit (f := red R) x (hx.map (red R))

/-- The point associated to a Lie algebra element. -/
def Lie.dualPt (v : G.Lie s) : G.pt (thick s) :=
  G.mkPt v.tan.dualPt (by rw [v.tan.pt_dualPt, pt.property])

lemma dualPt_val (v : G.Lie s) : v.dualPt.val = v.tan.dualPt := rfl

lemma eval_dualPt (v : G.Lie s) (x : G.alg.X.Raw) :
    v.dualPt.val.eval x = ⟨(0 : G.pt s).val.eval x, v.tan.raw x⟩ :=
  v.tan.eval_dualPt x

@[simp] lemma redDual_dualPt (v : G.Lie s) : G.redDual s v.dualPt = 0 :=
  pt.ext v.tan.map_red_dualPt

@[simp] lemma dualPt_zero : (0 : G.Lie s).dualPt = 0 := by
  apply pt.ext
  rw [dualPt_val, Lie.tan_zero, Scheme.Hom.Tangent.zero_dualPt]
  exact G.map_zero_val _ rfl

lemma dualPt_injective : Function.Injective (Lie.dualPt : G.Lie s → _) :=
  fun _ _ h => Lie.ext (Scheme.Hom.Tangent.dualPt_injective (congrArg pt.val h))

lemma exists_dualPt (x : G.pt (thick s)) (hx : G.redDual s x = 0) :
    ∃ v : G.Lie s, v.dualPt = x := by
  have h : G.alg.π.pt x.val = (G.alg.π.pt (0 : G.pt s).val).map (algebraMap R _) := by
    rw [pt.property, pt.property]
  obtain ⟨v,e⟩ := Scheme.Hom.Tangent.exists_dualPt x.val (congrArg pt.val hx) h
  exact ⟨⟨v⟩, pt.ext e⟩

set_option backward.isDefEq.respectTransparency false in
lemma dualPt_smul (r : R) (v : G.Lie s) :
    (r • v).dualPt = G.map (dualScale r) (thick_dualScale s r) v.dualPt := by
  apply pt.ext
  rw [val_map]
  apply Scheme.pt.eq_of_eval
  · simp [dualPt_val, Scheme.pt.support_map]
  intro x
  rw [Scheme.pt.eval_map, eval_dualPt, eval_dualPt]
  apply TrivSqZeroExt.ext
  · rfl
  · change (r • v).tan.raw x = r * v.tan.raw x
    rw [Lie.tan_smul, Scheme.Hom.Tangent.smul_raw]

lemma dualPt_lieMap (φ : R →+* R') (h : s.map φ = s') (v : G.Lie s) :
    (G.lieMap φ h v).dualPt = G.map (mapCoeff φ) (thick_map φ h) v.dualPt := by
  apply pt.ext
  rw [val_map, dualPt_val, dualPt_val, tan_lieMap, Scheme.Hom.tangentMap_dualPt]

@[simp] lemma dualPt_d (f : G ⟶ H) (v : G.Lie s) :
    (f.d s v).dualPt = f.pt _ v.dualPt := by
  apply pt.ext
  rw [dualPt_val, tan_d, Scheme.Hom.dPt_dualPt, ← alg_val, dualPt_val]

@[simp] lemma d_zero : (0 : G ⟶ H).d s = 0 := by
  apply LinearMap.ext
  intro
  apply dualPt_injective
  simp

lemma d_d (f : G ⟶ H) (g : H ⟶ K) (v : G.Lie s) :
    g.d s (f.d s v) = (f ≫ g).d s v := by simp

/-! ### Product differentiation -/

lemma prod_lie_ext {v w : (G.prod H).Lie s}
    (h : (fst _ _).d s v = (fst _ _).d s w) (k : (snd _ _).d s v = (snd _ _).d s w) :
    v = w :=
  dualPt_injective (prod_pt_ext (by rw [← dualPt_d, h, dualPt_d]) (by rw [← dualPt_d, k, dualPt_d]))

def pairLie (v : G.Lie s) (w : H.Lie s) : (G.prod H).Lie s :=
  (inl _ _).d s v + (inr _ _).d s w

@[simp] lemma fst_pairLie (v : G.Lie s) (w : H.Lie s) :
    (fst _ _).d s (pairLie v w) = v := by
  rw [pairLie, map_add, d_d, d_d, inl_fst, inr_fst]; simp

@[simp] lemma snd_pairLie (v : G.Lie s) (w : H.Lie s) :
    (snd _ _).d s (pairLie v w) = w := by
  rw [pairLie, map_add, d_d, d_d, inl_snd, inr_snd]; simp

@[simp] lemma pairLie_fst_snd (v : (G.prod H).Lie s) :
    pairLie ((fst _ _).d s v) ((snd _ _).d s v) = v :=
  prod_lie_ext (fst_pairLie ..) (snd_pairLie ..)

@[simp] lemma pairLie_zero : pairLie (0 : G.Lie s) (0 : H.Lie s) = 0 := by simp [pairLie]

@[simp] lemma dualPt_pairLie (v : G.Lie s) (w : H.Lie s) :
    (pairLie v w).dualPt = pairPt v.dualPt w.dualPt := by
  apply prod_pt_ext <;> rw [← dualPt_d] <;> simp

def prodLieEquiv (G H : AGp S) (s : S.pt R) : (G.prod H).Lie s ≃ₗ[R] G.Lie s × H.Lie s where
  __ := ((fst _ _).d s).prod ((snd _ _).d s)
  invFun p := pairLie p.1 p.2
  left_inv := pairLie_fst_snd
  right_inv _ := Prod.ext (fst_pairLie ..) (snd_pairLie ..)

lemma prodLieEquiv_apply (v : (G.prod H).Lie s) :
    prodLieEquiv G H s v = ((fst _ _).d s v, (snd _ _).d s v) := rfl

@[simp] lemma prodLieEquiv_pairLie (v : G.Lie s) (w : H.Lie s) :
    prodLieEquiv G H s (pairLie v w) = (v,w) :=
  by rw [prodLieEquiv_apply, fst_pairLie, snd_pairLie]

lemma symm_prodLieEquiv (p : G.Lie s × H.Lie s) :
    (prodLieEquiv G H s).symm p = pairLie p.1 p.2 := rfl

lemma d_inl (v : G.Lie s) : (inl G H).d s v = pairLie v 0 := by simp [pairLie]
lemma d_inr (w : H.Lie s) : (inr G H).d s w = pairLie 0 w := by
  rw [pairLie, map_zero, zero_add]

@[simp] lemma d_pair (f : G ⟶ H) (g : G ⟶ K) (v : G.Lie s) :
    (pair f g).d s v = pairLie (f.d s v) (g.d s v) := by
  apply dualPt_injective; simp

lemma d_copair_pairLie (f : G ⟶ K) (g : H ⟶ K) (v : G.Lie s) (w : H.Lie s) :
    (copair f g).d s (pairLie v w) = f.d s v + g.d s w := by
  rw [pairLie, map_add, d_d, d_d, inl_copair, inr_copair]

@[simp] lemma d_copair (f : G ⟶ K) (g : H ⟶ K) (v : (G.prod H).Lie s) :
    (copair f g).d s v = f.d s ((fst _ _).d s v) + g.d s ((snd _ _).d s v) := by
  rw [← d_copair_pairLie, pairLie_fst_snd]

@[simp] lemma lieMap_pairLie (φ : R →+* R') (h : s.map φ = s') (v : G.Lie s) (w : H.Lie s) :
    (G.prod H).lieMap φ h (pairLie v w) = pairLie (G.lieMap φ h v) (H.lieMap φ h w) := by
  apply prod_lie_ext <;> simp

/-! ### Additivity -/

@[simp] lemma dualPt_add (v w : G.Lie s) : (v+w).dualPt = v.dualPt + w.dualPt := by
  have h := dualPt_d (copair (𝟙 G) (𝟙 G)) (pairLie v w)
  simpa using h

def dualHom (G : AGp S) (s : S.pt R) : G.Lie s →+ G.pt (thick s) :=
  .mk' Lie.dualPt dualPt_add

@[simp] lemma dualHom_apply (v : G.Lie s) : G.dualHom s v = v.dualPt := rfl

@[simp] lemma dualPt_neg (v : G.Lie s) : (-v).dualPt = -v.dualPt :=
  map_neg (G.dualHom s) v

@[simp] lemma dualPt_sub (v w : G.Lie s) : (v-w).dualPt = v.dualPt - w.dualPt :=
  map_sub (G.dualHom s) v w

@[simp] lemma dualPt_sum {ι : Type*} (I : Finset ι) (v : ι → G.Lie s) :
    (∑ i ∈ I, v i).dualPt = ∑ i ∈ I, (v i).dualPt :=
  map_sum (G.dualHom s) _ _

lemma exact_dualHom (G : AGp S) (s : S.pt R) :
    Function.Exact (G.dualHom s) (G.redDual s) :=
  fun x => ⟨exists_dualPt x, by rintro ⟨v,rfl⟩; exact redDual_dualPt _⟩

@[simp] lemma d_add (f g : G ⟶ H) : (f + g).d s = f.d s + g.d s := by
  apply LinearMap.ext
  intro
  apply dualPt_injective
  simp

def dHom (G H : AGp S) (s : S.pt R) : (G ⟶ H) →+ G.Lie s →ₗ[R] H.Lie s :=
  .mk' (fun f => f.d s) d_add

@[simp] lemma dHom_apply (f : G ⟶ H) : dHom G H s f = f.d s := rfl

@[simp] lemma d_neg (f : G ⟶ H) : (-f).d s = -f.d s :=
  map_neg (dHom G H s) _

@[simp] lemma d_sub (f g : G ⟶ H) : (f - g).d s = f.d s - g.d s :=
  map_sub (dHom G H s) _ _

@[simp] lemma d_nsmul (n : ℕ) (f : G ⟶ H) : (n • f).d s = n • f.d s :=
  map_nsmul (dHom G H s) _ _

@[simp] lemma d_zsmul (n : ℤ) (f : G ⟶ H) : (n • f).d s = n • f.d s :=
  map_zsmul (dHom G H s) _ _

@[simp] lemma d_sum {ι : Type*} (I : Finset ι) (f : ι → (G ⟶ H)) :
    (∑ i ∈ I, f i).d s = ∑ i ∈ I, (f i).d s :=
  map_sum (dHom G H s) _ _

def dEnd (G : AGp S) (s : S.pt R) : G.End →+* Module.End R (G.Lie s) where
  __ := dHom G G s
  map_one' := d_one
  map_mul' := d_mul

@[simp] lemma dEnd_apply (f : G.End) : dEnd G s f = f.d s := rfl

@[simp] lemma d_natCast (n : ℕ) : (n : G.End).d s = n • LinearMap.id := by
  rw [end_natCast, d_nsmul, d_id]

@[simp] lemma d_intCast (n : ℤ) : (n : G.End).d s = n • LinearMap.id := by
  rw [end_intCast, d_zsmul, d_id]

/-! ### Project a dual number point to Lie -/

lemma exists_dualPt_sub_lift (x : G.pt (thick s)) :
    ∃ v : G.Lie s, v.dualPt = x - G.liftDual s (G.redDual s x) :=
  exists_dualPt _ (by simp)

def dlog (G : AGp S) (s : S.pt R) : G.pt (thick s) →+ G.Lie s :=
  .mk' (fun x => (exists_dualPt_sub_lift x).choose) (by
    intro x y
    apply dualPt_injective
    rw [dualPt_add, (exists_dualPt_sub_lift _).choose_spec, (exists_dualPt_sub_lift _).choose_spec,
      (exists_dualPt_sub_lift _).choose_spec, map_add, map_add]
    abel)

@[simp] lemma dualPt_dlog (x : G.pt (thick s)) :
    (G.dlog s x).dualPt = x - G.liftDual s (G.redDual s x) :=
  (exists_dualPt_sub_lift x).choose_spec

@[simp] lemma dlog_dualPt (v : G.Lie s) : G.dlog s v.dualPt = v := by
  apply dualPt_injective
  simp

@[simp] lemma dlog_liftDual (x : G.pt s) : G.dlog s (G.liftDual s x) = 0 := by
  apply dualPt_injective
  simp

@[simp] lemma dlog_pt (f : G ⟶ H) (x : G.pt (thick s)) :
    H.dlog s (f.pt _ x) = f.d s (G.dlog s x) := by
  apply dualPt_injective
  rw [dualPt_d, dualPt_dlog, dualPt_dlog]
  simp

lemma dual_decomp (x : G.pt (thick s)) :
    ∃ y : G.pt s, ∃ v : G.Lie s, x = G.liftDual s y + v.dualPt :=
  ⟨G.redDual s x, G.dlog s x, by simp⟩

lemma dlog_map (φ : R →+* R') (h : s.map φ = s') (x : G.pt (thick s)) :
    G.dlog s' (G.map (mapCoeff φ) (thick_map φ h) x) = G.lieMap φ h (G.dlog s x) := by
  obtain ⟨y,v,rfl⟩ := dual_decomp x
  have : G.map (mapCoeff φ) (thick_map φ h) (G.liftDual s y) =
      G.liftDual s' (G.map φ h y) := by
    apply pt.ext; simp [val_map, val_liftDual, mapCoeff_comp_algebraMap]
  rw [map_add, this, ← dualPt_lieMap φ h]; simp

lemma dlog_dualScale (r : R) (x : G.pt (thick s)) :
    G.dlog s (G.map (dualScale r) (thick_dualScale s r) x) = r • G.dlog s x := by
  obtain ⟨y,v,rfl⟩ := dual_decomp x
  have : G.map (dualScale r) (thick_dualScale s r) (G.liftDual s y) = G.liftDual s y := by
    apply pt.ext; simp [val_map, val_liftDual, dualScale_comp]
  rw [map_add, this, ← dualPt_smul]; simp

/-! ### Exactness -/

lemma d_injective (f : G ⟶ H) (h : Function.Injective (f.pt (thick s))) :
    Function.Injective (f.d s) :=
  fun _ _ e => dualPt_injective (h (by rw [← dualPt_d, ← dualPt_d, e]))

lemma d_surjective (f : G ⟶ H) (h : Function.Surjective (f.pt (thick s))) :
    Function.Surjective (f.d s) := by
  intro v
  obtain ⟨x,hx⟩ := h v.dualPt
  exact ⟨G.dlog s x, by rw [← dlog_pt, hx, dlog_dualPt]⟩

lemma d_exact (f : G ⟶ H) (g : H ⟶ K)
    (h : Function.Exact (f.pt (thick s)) (g.pt (thick s))) :
    Function.Exact (f.d s) (g.d s) := by
  intro v
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (h v.dualPt).mp (by rw [← dualPt_d, e, dualPt_zero])
    exact ⟨G.dlog s x, by rw [← dlog_pt, hx, dlog_dualPt]⟩
  · rintro ⟨w,rfl⟩
    apply dualPt_injective
    rw [dualPt_d, dualPt_d, dualPt_zero]
    exact (h _).mpr ⟨_,rfl⟩

instance : Subsingleton ((trivialGp S).Lie s) :=
  dualPt_injective.subsingleton

namespace Extension

variable {f : G ⟶ H} {g : H ⟶ K} (h : Extension f g)
include h

lemma inj_d (s : S.pt R) : Function.Injective (f.d s) :=
  d_injective _ (h.inj _)

lemma surj_d (s : S.pt R) : Function.Surjective (g.d s) :=
  d_surjective _ (h.surj _)

lemma exact_d (s : S.pt R) : Function.Exact (f.d s) (g.d s) :=
  d_exact _ _ (h.exact _)

lemma zero_d (v : G.Lie s) : g.d s (f.d s v) = 0 :=
  (h.exact_d s _).mpr ⟨_,rfl⟩

end Extension

variable {k : Type} [Field k] {A B C : AGp (Sp k)}

lemma Extension.finrank {f : G ⟶ H} {g : H ⟶ K} (h : Extension f g) (p : S.pt k) :
    Module.finrank k (H.Lie p) = Module.finrank k (G.Lie p) + Module.finrank k (K.Lie p) := by
  rw [← (g.d p).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (h.surj_d p), finrank_top,
    (h.exact_d p).linearMap_ker_eq, LinearMap.finrank_range_of_inj (h.inj_d p), add_comm]

lemma Extension.dim {f : A ⟶ B} {g : B ⟶ C} (h : Extension f g) :
    B.dim = A.dim + C.dim :=
  h.finrank _

lemma finrank_lie_prod (p : S.pt k) :
    Module.finrank k ((G.prod H).Lie p) = Module.finrank k (G.Lie p) + Module.finrank k (H.Lie p) :=
  (prodLieEquiv G H p).finrank_eq.trans Module.finrank_prod

@[simp] lemma dim_prod : (A.prod B).dim = A.dim + B.dim :=
  finrank_lie_prod _

lemma dim_iso (e : A ≅ B) : A.dim = B.dim :=
  (dEquiv e _).finrank_eq

@[simp] lemma dim_trivialGp : (trivialGp (Sp k)).dim = 0 :=
  Module.finrank_zero_of_subsingleton

/-! ### Cartesian arrows -/

variable {T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U}
variable {G' H' : AGp T} {G'' : AGp U} {t : T.pt R} {t' : T.pt R'}

omit [IsLocalRing R] in
lemma thick_pt (e : u.pt s = t) : u.pt (thick s) = thick t := by
  rw [thick, Scheme.pt.pt_map, e]

namespace Cart

omit [IsLocalRing R] in
lemma alg_zero (a : Cart u G G') (e : u.pt s = t) :
    a.alg.hom.pt (0 : G.pt s).val = (0 : G'.pt t).val := by
  rw [← pt_val _ e, map_zero]

/-- Lie identification via a Cartesian arrow. -/
def d (a : Cart u G G') (e : u.pt s = t) : G.Lie s ≃ₗ[R] G'.Lie t :=
  (Lie.tanEquiv _ _).trans <|
    (LinearEquiv.ofBijective _ (Scheme.Hom.bijective_dPt_of_isPullback a.alg.pb
      (a.alg_zero e))).trans (Lie.tanEquiv _ _).symm

lemma tan_d (a : Cart u G G') (e : u.pt s = t) (v : G.Lie s) :
    (a.d e v).tan = a.alg.hom.dPt u a.alg.over (a.alg_zero e) v.tan := rfl

lemma d_raw (a : Cart u G G') (e : u.pt s = t) (v : G.Lie s) (f : G'.alg.X.Raw) :
    (a.d e v).tan.raw f = v.tan.raw (a.alg.hom.rawMap f) := by
  rw [tan_d, Scheme.Hom.dPt_raw]

@[simp] lemma dualPt_d (a : Cart u G G') (e : u.pt s = t) (v : G.Lie s) :
    (a.d e v).dualPt = a.pt (thick_pt e) v.dualPt := by
  apply AGp.pt.ext
  rw [dualPt_val, tan_d, Scheme.Hom.dPt_dualPt, pt_val, dualPt_val]

@[simp] lemma dualPt_symm_d (a : Cart u G G') (e : u.pt s = t) (v : G'.Lie t) :
    ((a.d e).symm v).dualPt = (a.pt (thick_pt e)).symm v.dualPt := by
  apply (a.pt (thick_pt e)).injective
  rw [← dualPt_d _ e, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma d_lieMap (a : Cart u G G') (e : u.pt s = t) (e' : u.pt s' = t')
    (φ : R →+* R') (hs : s.map φ = s') (ht : t.map φ = t') (w : G.Lie s) :
    a.d e' (G.lieMap φ hs w) = G'.lieMap φ ht (a.d e w) := by
  apply dualPt_injective
  simp only [dualPt_d, dualPt_lieMap]
  exact a.pt_map ..

lemma dlog_pt (a : Cart u G G') (e : u.pt s = t) (x : G.pt (thick s)) :
    G'.dlog t (a.pt (thick_pt e) x) = a.d e (G.dlog s x) := by
  obtain ⟨y,v,rfl⟩ := dual_decomp x
  have : a.pt (thick_pt e) (G.liftDual s y) = G'.liftDual t (a.pt e y) := a.pt_map ..
  rw [map_add, this, ← dualPt_d _ e]; simp only [map_add, dlog_liftDual, dlog_dualPt, zero_add]

variable {a : Cart u G G'} {b : Cart u H H'} {f : G ⟶ H} {g : G' ⟶ H'}

lemma Comm.d (h : a.Comm b f g) (e : u.pt s = t) (w : G.Lie s) :
    b.d e (f.d s w) = g.d t (a.d e w) := by
  apply dualPt_injective; simp [h.pt]

lemma Comm.symm_d (h : a.Comm b f g) (e : u.pt s = t) (w : G'.Lie t) :
    (b.d e).symm (g.d t w) = f.d s ((a.d e).symm w) := by
  apply (b.d e).injective; simp [h.d]

@[simp] lemma d_liftMap (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H')
    (e : u.pt s = t) (w : G.Lie s) :
    b.d e ((a.liftMap b g).d s w) = g.d t (a.d e w) :=
  (a.comm_liftMap b g).d e w

@[simp] lemma d_iso (a : Cart u G G') (b : Cart u H G') (e : u.pt s = t) (w : G.Lie s) :
    b.d e ((a.iso b).hom.d s w) = a.d e w := by
  rw [(a.comm_iso b).d, d_id]; rfl

@[simp] lemma cast_d (a : Cart u G G') {u' : S ⟶ T} (w : u = u') (e : u'.pt s = t) :
    (a.cast w).d e = a.d (by rw [w]; exact e) := by
  subst u'; rfl

lemma comp_d (a : Cart u G G') (a' : Cart v G' G'') {p : U.pt R}
    (e : u.pt s = t) (e' : v.pt t = p) (w : G.Lie s) :
    (a.comp a').d (by simpa only [Scheme.pt.pt_comp, e] using e') w = a'.d e' (a.d e w) := by
  apply dualPt_injective
  simp only [dualPt_d]
  exact comp_pt ..

@[simp] lemma id_d (w : G.Lie s) : (id G).d (Scheme.pt.pt_id _) w = w := by
  apply dualPt_injective
  rw [dualPt_d]
  exact id_pt ..

@[simp] lemma ofIso_d (i : G ≅ H) (w : G.Lie s) :
    (ofIso i).d (Scheme.pt.pt_id _) w = i.hom.d s w := by
  apply dualPt_injective
  rw [dualPt_d, AGp.dualPt_d]
  exact ofIso_pt ..

@[simp] lemma prod_d (a : Cart u G G') (b : Cart u H H') (e : u.pt s = t)
    (w : (G.prod H).Lie s) :
    (a.prod b).d e w =
      pairLie (a.d e ((fst _ _).d s w)) (b.d e ((snd _ _).d s w)) := by
  apply dualPt_injective; simp

end Cart

@[simp] lemma d_baseChange (g : G' ⟶ H') (e : u.pt s = t) (w : (G'.baseChange u).Lie s) :
    (H'.cart u).d e ((g.baseChange u).d s w) = g.d t ((G'.cart u).d e w) :=
  (comm_baseChange g u).d e w

lemma Cart.dim {l : Type} [Field l] {A' : AGp (Sp l)} {r : Sp k ⟶ Sp l}
    (a : Cart r A A') : A.dim = A'.dim :=
  (a.d (s := Sp.pt (.id k)) rfl).finrank_eq.trans (finrank_lie_eq ..)

@[simp] lemma dim_baseChange {l : Type} [Field l] (r : Sp l ⟶ Sp k) :
    (A.baseChange r).dim = A.dim :=
  (A.cart r).dim

end OAI.NumberTheory.Transcendence.AGp
