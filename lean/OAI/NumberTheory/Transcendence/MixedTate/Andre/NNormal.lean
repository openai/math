module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NFixed
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NProductW
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NProductPD

/-! # A normal form via push, pull and Weyl -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable [Kit]

/-- Span of classes g_* h^* W k_* 1. -/
def N (X : SP) (i : ℤ) : Submodule ℚ (X.H ℚ i) :=
  Submodule.span ℚ {x |
    ∃ (S T U : SP) (g : T.alg ⟶ X.alg) (h : T.alg ⟶ S.alg) (k : U.alg ⟶ S.alg)
      (e : S.Emb), ∃ L, e.Polarity L ∧
      ∃ (a b : ℤ) (dk : (0 : ℤ) - 2*U.dim = a - 2*S.dim) (dw : a+b = 2*S.dim)
        (dg : b - 2*T.dim = i - 2*X.dim),
        x = pf g dg (pb h (W L dw (pf k dk (one U))))}

variable {X Y S T U : SP} {i j a b : ℤ}

lemma N_gen (g : T.alg ⟶ X.alg) (h : T.alg ⟶ S.alg) (k : U.alg ⟶ S.alg)
    {e : S.Emb} {L} (p : e.Polarity L)
    (dk : (0 : ℤ) - 2*U.dim = a - 2*S.dim) (dw : a+b = 2*S.dim)
    (dg : b - 2*T.dim = i - 2*X.dim) :
    pf g dg (pb h (W L dw (pf k dk (one U)))) ∈ N X i :=
  Submodule.subset_span ⟨_,_,_,g,h,k,e,L,p,a,b,dk,dw,dg,rfl⟩

lemma N_fix (X : SP) (i : ℤ) : N X i ≤ Fix X i := by
  rw [N, Submodule.span_le]
  rintro _ ⟨S,T,U,g,h,k,e,L,p,a,b,dk,dw,dg,rfl⟩
  exact fix_pf _ _ (fix_pb _ (fix_rev wc p dw (fix_pf k _ (fix_unit U))))

lemma N_pf (f : X.alg ⟶ Y.alg) (d) {x} (hx : x ∈ N X i) :
    pf f d x ∈ N Y j := by
  change x ∈ (N Y j).comap (pf f d)
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨S,T,U,g,h,k,e,L,p,a,b,dk,dw,dg,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, pf_pf]
  exact N_gen _ _ _ p _ _ _

lemma N_cup [AlgKit] {A : X.H ℚ 2} (ha : Hyper A)
    (d : 2+i = j) {x} (hx : x ∈ N X i) : cupH d A x ∈ N X j := by
  change x ∈ (N X j).comap (cupH d A)
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨S,T,U,g,h,k,e,L,p,a,b,dk,dw,dg,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, even_comm (by simp) d, projection _ _ _ rfl]
  apply N_pf
  let z := W L dw (pf k dk (one U))
  rw [← even_comm (i := 2) (by simp) (add_comm 2 b)]
  change pb g A ∈ (N T _).comap ((cupH (add_comm 2 b)).flip (pb h z))
  refine alg_le ?_ (AlgKit.hyper (ha.pull g))
  intro R f df
  rw [Submodule.mem_comap, LinearMap.flip_apply, projection _ _ _ (zero_add b),
    one_cup, ← pb_comp]
  exact N_gen f _ k p dk dw _

lemma pair_ext_right (h : i+j = 2 * X.dim) {x y : X.H ℚ j}
    (e : ∀ z, pair X h z x = pair X h z y) : x = y :=
  pair_ext (j := i) (by omega) fun z => by rw [pair_swap _ x, pair_swap _ y, e]

lemma N_pb_W (f : Y.alg ⟶ X.alg) {e : X.Emb} {L} (p : e.Polarity L)
    (d : i+j = 2 * X.dim) {x} (hx : x ∈ N X i) :
    pb f (W L d x) ∈ N Y j := by
  change x ∈ (N Y j).comap (pb f ∘ₗ W L d)
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨S,T,U,g,h,k,e',M,q,a,b,dk,dw,dg,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply]
  have xs := dim_prod X S
  have yu := dim_prod Y U
  have du : (0 : ℤ) - 2*T.dim = (i+a) - 2*(X.prod S).dim := by omega
  have dv : (i+a)+(j+b) = 2*(X.prod S).dim := by omega
  have dr : (j+b) - 2*(Y.prod U).dim = j - 2*Y.dim := by omega
  obtain ⟨P,hP⟩ := pol_exists (e.segre e')
  obtain ⟨r,hr,eq⟩ := W_segre p q hP d dw dv rfl
  apply ((N Y j).smul_mem_iff hr).mp
  have key := (N Y j).smul_mem (mu X S / mu Y U)
    (N_gen (Y.fst U) (bimap f k) (duo g h) hP du dv dr)
  refine (congrArg (· ∈ N Y j) ?_).mp key
  obtain ⟨t,dt⟩ : ∃ t, t+j = 2 * Y.dim := ⟨_, sub_add_cancel _ _⟩
  refine pair_ext_right dt (fun y => ?_)
  have df : t - 2*Y.dim = i - 2*X.dim := by omega
  have db : t - 2*(Y.prod U).dim = (i+a) - 2*(X.prod S).dim := by omega
  -- left side: combine into the product Weyl
  conv_lhs =>
    rw [map_smul, pair_pf,
      ← pf_pair _ db dv,
      ← LinearMap.smul_apply, ← map_smul,
      ← box_one y U, ← box_pf f k df dk (add_zero t) rfl,
      ← W_pair (pol_hl hP), eq, map_smul, LinearMap.smul_apply,
      pair_pf, pb_duo, pair_assoc _ (add_zero b), cup_one]
  rw [map_smul, ← pf_pair _ df d,
    ← W_pair (pol_hl p), pair_pf]

lemma N_W {e : X.Emb} {L} (p : e.Polarity L)
    (d : i+j = 2 * X.dim) {x} (hx : x ∈ N X i) :
    W L d x ∈ N X j := by
  simpa using N_pb_W (𝟙 X.alg) p d hx

attribute [local instance] finiteQ

lemma N_pre_W {e : X.Emb} {L} (p : e.Polarity L)
    (d : i+j = 2 * X.dim) {y} (hy : y ∈ N X j) :
    ∃ x ∈ N X i, W L d x = y := by
  have r : j+i = 2 * X.dim := by omega
  let f := W L d ∘ₗ W L r
  let f' : N X j →ₗ[ℚ] N X j := f.restrict (fun _ h => N_W p d (N_W p r h))
  have hi : Injective f' := fun _ _ h => Subtype.ext
    ((W_bijective (pol_hl p) r).1 ((W_bijective (pol_hl p) d).1 (congrArg Subtype.val h)))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hi ⟨y,hy⟩
  exact ⟨_, N_W p r z.property, congrArg Subtype.val hz⟩

lemma N_pb (f : Y.alg ⟶ X.alg) {x} (hx : x ∈ N X i) :
    pb f x ∈ N Y i := by
  obtain ⟨L,p⟩ := pol_exists (emb_exists X).some
  obtain ⟨z,hz,rfl⟩ := N_pre_W p (sub_add_cancel _ _) hx
  exact N_pb_W f p _ hz

lemma N_unit (X : SP) : one X ∈ N X 0 := by
  obtain ⟨L,p⟩ := pol_exists (emb_exists X).some
  have d : 0 + 2 * (X.dim : ℤ) = 2 * X.dim := zero_add _
  have h := N_gen (𝟙 X.alg) (𝟙 X.alg) (𝟙 X.alg) p rfl d rfl
  rw [pf_id, pb_id, pf_id] at h
  obtain ⟨y,hy,e⟩ := N_pre_W p d h
  rwa [← (W_bijective (pol_hl p) d).1 e]

lemma N_nonisotropic (d : i+j = 2 * X.dim) {x} (hx : x ∈ N X i)
    (h : ∀ y ∈ N X j, pair X d x y = 0) :
    x = 0 := by
  obtain rfl : j = 2 * (X.dim : ℤ) - i := by omega
  obtain ⟨L,p,pos⟩ := pol_positive (emb_exists X).some
  have he := h _ (N_W p d hx)
  rw [pair_apply, LinearEquiv.map_eq_zero_iff] at he
  exact pos.anisotropic (W_spec pos.hl i) (N_fix X i hx) he

open Module

def N_pair (X : SP) (d : i+j = 2 * X.dim) : N X i →ₗ[ℚ] Dual ℚ (N X j) :=
  (pair X d).compl₁₂ (N X i).subtype (N X j).subtype

lemma N_pair_inj (d : i+j = 2 * X.dim) : Injective (N_pair X d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Subtype.ext (N_nonisotropic d x.property
    (fun y hy => LinearMap.congr_fun hx (⟨y,hy⟩ : N X j)))

def N_pd (X : SP) (d : i+j = 2 * X.dim) : N X i ≃ₗ[ℚ] Dual ℚ (N X j) :=
  LinearEquiv.ofBijective (N_pair X d)
    (two_dual (N_pair_inj d) (N_pair_inj (by omega)))

/-- PD-orthogonal projection onto N. -/
def project (X : SP) (i : ℤ) : X.H ℚ i →ₗ[ℚ] X.H ℚ i :=
  let j := 2 * (X.dim : ℤ) - i
  have d : i+j = 2 * X.dim := by dsimp [j]; omega
  (N X i).subtype ∘ₗ (N_pd X d).symm.toLinearMap ∘ₗ (pair X d).compl₂ (N X j).subtype

lemma project_mem (x : X.H ℚ i) : project X i x ∈ N X i := Subtype.property _

lemma project_pair (d : i+j = 2 * X.dim) (x : X.H ℚ i) {y} (hy : y ∈ N X j) :
    pair X d (project X i x) y = pair X d x y := by
  obtain rfl : j = 2 * (X.dim : ℤ) - i := by omega
  change N_pd X d ((N_pd X d).symm _) ⟨y,hy⟩ = _
  rw [LinearEquiv.apply_symm_apply]; rfl

lemma project_eq (x : X.H ℚ i) {z} (hz : z ∈ N X i)
    (h : ∀ {j} (d : i+j = 2 * X.dim), ∀ y ∈ N X j, pair X d x y = pair X d z y) :
    project X i x = z := by
  have d : i + (2 * (X.dim : ℤ) - i) = 2 * X.dim := by omega
  refine sub_eq_zero.mp (N_nonisotropic d ((N X i).sub_mem (project_mem x) hz)
    (fun y hy => ?_))
  rw [map_sub, LinearMap.sub_apply, project_pair _ _ hy, h d y hy, sub_self]

lemma project_unit (X : SP) : project X 0 (one X) = one X :=
  project_eq _ (N_unit X) (fun _ _ _ => rfl)

lemma project_pb (f : Y.alg ⟶ X.alg) (x : X.H ℚ i) :
    project Y i (pb f x) = pb f (project X i x) := by
  refine project_eq _ (N_pb f (project_mem x)) ?_
  intro j d y hy
  have b : i + (2 * (X.dim : ℤ) - i) = 2 * X.dim := by omega
  rw [← pair_pf f (by omega) b, ← pair_pf f (by omega) b,
    project_pair _ _ (N_pf _ _ hy)]

lemma project_cup [AlgKit] {L} (hl : Hyper (X := X) L) (d : 2+i = j) (x : X.H ℚ i) :
    project X j (cupH d L x) = cupH d L (project X i x) := by
  refine project_eq _ (N_cup hl d (project_mem x)) ?_
  intro k h y hy
  rw [pair_even_assoc (by simp) _ rfl, pair_even_assoc (by simp) _ rfl,
    project_pair _ _ (N_cup hl _ hy)]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
