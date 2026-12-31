module
public import OAI.NumberTheory.Langlands.Period.Classic.Tail
public import OAI.NumberTheory.Langlands.Period.Build.Kummer

/-!
# Classical crystalline ring in de Rham
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

section
variable {k A L D : Type} [CommRing k] [CommRing A] [CommRing L] [CommRing D]
variable [Algebra k A] [Algebra k L] [Algebra k D]

lemma fraction_lift (i : A →ₐ[k] L) (a : A)
    (inj : Function.Injective i) (u : IsUnit (i a))
    (all : ∀ x : L, ∃ (n : ℕ) (z : A), i z = (i a)^n * x)
    (f : A →ₐ[k] D) (unit : IsUnit (f a)) :
    ∃ g : L →ₐ[k] D, ∀ x, g (i x) = f x := by
  let : Algebra A L := i.toAlgebra
  have : IsScalarTower k A L :=
    IsScalarTower.of_algebraMap_eq (fun r => (i.commutes r).symm)
  have : IsLocalization.Away a L := by
    refine IsLocalization.Away.mk _ u (fun x => ?_) (fun b c e => ⟨0,?_⟩)
    · obtain ⟨n,z,h⟩ := all x
      exact ⟨n,z,by rw [mul_comm]; exact h.symm⟩
    · rw [inj e]
  have h : ∀ x : Submonoid.powers a, IsUnit (f x.val) := by
    rintro ⟨-,n,rfl⟩
    simpa using unit.pow n
  refine ⟨IsLocalization.liftAlgHom h, fun x => ?_⟩
  rw [IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq h x

end

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

variable [Theta] [TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization]


variable (p)
def full : OpenPlus p →ₐ[ℚ_[p]] plus p :=
  (broad p).codRestrict _ broad_mem

def tplus : plus p := full p (t ..)

def liftDR : plus p →ₐ[ℚ_[p]] BdR p :=
  (Build.germ p Build.tail_one).comp (plus p).val

lemma liftDR_injective : Function.Injective (liftDR p) :=
  (Build.germ_injective Build.tail_one).comp Subtype.val_injective

section
omit [TLaws]
variable {p}

lemma lift_full (x) :
    liftDR p (full p x) = algebraMap _ (BdR p) (BCris.ofPlus p x) :=
  (Build.germ_res Build.tail_one Build.all_one _ x).trans (Build.germ_allPlus x)

lemma lift_t : liftDR p (tplus p) = BdR.t p := by
  rw [tplus,lift_full,BCris.ofPlus_t,BCris.map_t]

def Cleared (x : BdR p) (n : ℕ) : Prop :=
  BdR.t p ^ n * x ∈ (liftDR p).range

lemma Cleared.mono {x} {n m} (h : Cleared (p:=p) x n) (le : n ≤ m) : Cleared x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold Cleared
  rw [add_comm,pow_add,mul_assoc]
  exact mul_mem (pow_mem (show BdR.t p ∈ (liftDR p).range from ⟨_,lift_t⟩) k) h

lemma clear_lift (x) : Cleared (liftDR p x) 0 := ⟨x, by simp⟩

/-- Classical crystalline period ring: A_cris[1/p], with t inverted, in BdR. -/
def crystalline (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (BdR p) where
  carrier := {x | ∃ n, Cleared x n}
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    refine ⟨max n m,?_⟩
    rw [Cleared,mul_add]
    exact add_mem (h.mono (le_max_left n m)) (g.mono (le_max_right n m))
  mul_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    refine ⟨n+m,?_⟩
    rw [Cleared,pow_add,mul_mul_mul_comm]
    exact mul_mem h g
  algebraMap_mem' a := ⟨0,by rw [← (liftDR p).commutes]; exact clear_lift _⟩

abbrev C (p : ℕ) [Fact p.Prime] := ↥(crystalline p)

namespace C

variable (p)

def embed : C p →ₐ[ℚ_[p]] BdR p := (crystalline p).val

def ofPlus : plus p →ₐ[ℚ_[p]] C p :=
  (liftDR p).codRestrict _ (fun x => ⟨_,clear_lift x⟩)

variable {p}

theorem mem (x : BCris p) : algebraMap _ (BdR p) x ∈ crystalline p := by
  obtain ⟨n,y,e⟩ := BCris.clear x
  exact ⟨n,full p y, (lift_full y).trans (by rw [e,map_mul,map_pow,BCris.map_t])⟩

variable (p)

def compare : BCris p →ₐ[ℚ_[p]] C p :=
  (IsScalarTower.toAlgHom ..).codRestrict _ mem

def u : C p := compare p (BCris.t p)

lemma embed_u : embed p (u p) = BdR.t p := BCris.map_t p

lemma unit : IsUnit (u p) := (BCris.isUnit_t p).map (compare p)

lemma embed_injective : Function.Injective (embed p) := Subtype.val_injective

variable {p}

lemma full_eq (x) :
    ofPlus p (full p x) = compare p (BCris.ofPlus p x) :=
  Subtype.ext (lift_full x)

lemma u_eq : ofPlus p (tplus p) = u p := by
  rw [tplus,full_eq,BCris.ofPlus_t]; rfl

theorem clears (x : C p) : ∃ n : ℕ, ∃ y, ofPlus p y = (u p)^n * x := by
  obtain ⟨n,y,e⟩ := x.property
  refine ⟨n,y,embed_injective p ?_⟩
  rw [map_mul,map_pow,embed_u]
  exact e

variable (p)

/-- Frobenius on the classical plus ring. -/
def Fplus : plus p →ₐ[ℚ_[p]] plus p :=
  ((phi p).comp (plus p).val).codRestrict _ (fun _ => phi_mem _)

omit [Theta] [PeriodRings] [PeriodRingModel] [PeriodRealization] in
lemma Fplus_injective : Function.Injective (Fplus p) :=
  fun _ _ e => Subtype.ext (B.phi_injective (h := tailFits p) (congrArg Subtype.val e))

variable {p}

omit [Theta] [PeriodRings] [PeriodRingModel] [PeriodRealization] in
lemma Fplus_full (x) : Fplus p (full p x) = full p (B.frob p _ x) :=
  Subtype.ext (phi_broad x)

lemma Fplus_t :
    ofPlus p (Fplus p (tplus p)) = compare p (BCris.phi p (BCris.t p)) := by
  rw [tplus,Fplus_full,full_eq, ← BCris.phi_ofPlus, BCris.ofPlus_t]

end C
end
namespace C

lemma ofPlus_injective : Function.Injective (ofPlus p) :=
  fun _ _ e => liftDR_injective p (congrArg Subtype.val e)

lemma compare_injective : Function.Injective (compare p) :=
  fun _ _ e => BCris.injective_of_realization p (congrArg Subtype.val e)

lemma exists_F : ∃ g : C p →ₐ[ℚ_[p]] C p,
    ∀ x, g (ofPlus p x) = ofPlus p (Fplus p x) := by
  apply fraction_lift (ofPlus p) (tplus p) (ofPlus_injective p)
    (by rw [u_eq]; exact unit p) (fun x => by rw [u_eq]; exact clears x)
    ((ofPlus p).comp (Fplus p))
  rw [AlgHom.comp_apply,Fplus_t]
  exact ((BCris.isUnit_t p).map _).map _

def F : C p →ₐ[ℚ_[p]] C p := (exists_F p).choose

variable {p}

lemma F_ofPlus (x) : F p (ofPlus p x) = ofPlus p (Fplus p x) :=
  (exists_F p).choose_spec x

lemma F_u : F p (u p) = compare p (BCris.phi p (BCris.t p)) := by
  rw [← u_eq,F_ofPlus,Fplus_t]

theorem F_compare (x : BCris p) :
    F p (compare p x) = compare p (BCris.phi p x) := by
  obtain ⟨n,y,e⟩ := BCris.clear x
  have h : F p (compare p (BCris.t p ^ n * x)) =
      compare p (BCris.phi p (BCris.t p ^ n * x)) := by
    rw [← e,← full_eq,F_ofPlus,Fplus_full,full_eq,BCris.phi_ofPlus]
  simp only [map_mul,map_pow] at h
  rw [← F_u] at h
  exact (((unit p).map (F p)).pow n).mul_left_cancel h

theorem F_injective (p : ℕ) [Fact p.Prime] : Function.Injective (F p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,y,e⟩ := clears x
  have : ofPlus p (Fplus p y) = 0 := by rw [← F_ofPlus,e,map_mul,hx,mul_zero]
  have hy : y = 0 := Fplus_injective p (ofPlus_injective p (by simpa using this))
  exact ((unit p).pow n).mul_left_cancel (by rw [← e,hy,map_zero,mul_zero])

section
omit [TLaws]

lemma decomp (x : C p) :
    ∃ y z, x = ofPlus p y * compare p z := by
  obtain ⟨n,y,e⟩ := clears x
  obtain ⟨z,hz⟩ := ((BCris.isUnit_t p).pow n).exists_right_inv
  refine ⟨y,z,?_⟩
  rw [e,mul_right_comm,u,← map_pow,← map_mul,hz,map_one,one_mul]

def actPlus (g : Gp p) : plus p →ₐ[ℚ_[p]] plus p :=
  ((B.galois tail g).comp (plus p).val).codRestrict _ (fun x => plus_galois g x.property)

lemma smul_ofPlus (g : Gp p) (x : plus p) :
    g • embed p (ofPlus p x) = embed p (ofPlus p (actPlus g x)) :=
  Build.smul_germ Build.tail_one g x.val

lemma smul_compare (g : Gp p) (x : BCris p) :
    g • embed p (compare p x) = embed p (compare p (g • x)) :=
  BdR.smul_cris g x

lemma stable (g : Gp p) (x) : g • embed p x ∈ crystalline p := by
  obtain ⟨y,z,rfl⟩ := decomp x
  rw [map_mul,smul_mul',smul_ofPlus,smul_compare,← map_mul]
  exact (ofPlus p (actPlus g y) * compare p (g • z)).property

def act (g : Gp p) : C p →ₐ[ℚ_[p]] C p :=
  ((MulSemiringAction.toAlgHom _ _ g).comp (embed p)).codRestrict _ (stable g)

lemma embed_act (g : Gp p) (x : C p) : embed p (act g x) = g • embed p x := rfl

lemma act_ofPlus (g : Gp p) (x) : act g (ofPlus p x) = ofPlus p (actPlus g x) :=
  embed_injective p (smul_ofPlus g x)

lemma act_compare (g : Gp p) (x) : act g (compare p x) = compare p (g • x) :=
  embed_injective p (smul_compare g x)

omit [Theta] [PeriodRings] [PeriodRingModel] [PeriodRealization] in
lemma act_Fplus (g : Gp p) (x) :
    actPlus g (Fplus p x) = Fplus p (actPlus g x) :=
  Subtype.ext (B.phi_smul g x.val 1 (tailFits p)).symm

lemma mer (x : C p) : embed p x ∈ Build.mer p := by
  obtain ⟨y,z,rfl⟩ := decomp x
  rw [map_mul]
  exact mul_mem (Build.germ_mem y.val) (Build.cris_mem z)
end

lemma act_F (g : Gp p) (x) : act g (F p x) = F p (act g x) := by
  obtain ⟨y,z,rfl⟩ := decomp x
  simp only [map_mul,act_ofPlus,act_compare,F_ofPlus,F_compare,act_Fplus,BCris.smul_phi]

omit [TLaws] in
lemma uniform {V : Submodule ℚ_[p] (C p)} (fin : V.FG) :
    ∃ n : ℕ, ∀ x ∈ V, (u p)^n * x ∈ (ofPlus p).range := by
  choose k y h using clears (p:=p)
  obtain ⟨s,e⟩ := fin
  let n := s.sup k
  suffices V ≤ (ofPlus p).range.toSubmodule.comap (LinearMap.mulLeft ℚ_[p] ((u p)^n)) from
    ⟨n, this⟩
  rw [← e,Submodule.span_le]
  intro x hx
  change (u p)^n * x ∈ (ofPlus p).range
  have le : k x ≤ n := Finset.le_sup hx
  rw [← Nat.sub_add_cancel le,pow_add,mul_assoc]
  exact mul_mem (pow_mem (show u p ∈ (ofPlus p).range from ⟨_,u_eq⟩) _) ⟨_,h x⟩

lemma scalar_u (n : ℕ) :
    F p ((u p)^n) = (p:ℚ_[p])^n • ((u p)^n) := by
  rw [map_pow,F_u,BCris.phi_t,map_mul,map_natCast,mul_pow,Algebra.smul_def,map_pow,map_natCast]
  rfl

/-- Any finite subspace stable by inverse Frobenius in the
classical ring lies in our ring. -/
theorem narrow {V : Submodule ℚ_[p] (C p)} (fin : V.FG)
    (h : ∀ x ∈ V, ∃ y ∈ V, F p y = x) (x) (hx : x ∈ V) :
    x ∈ (compare p).range := by
  obtain ⟨n,c⟩ := uniform fin
  have back (w : V) :
      ∃ v : V, F p ((u p)^n * v.val) = (u p)^n * w.val := by
    obtain ⟨v,hv,e⟩ := h _ (V.smul_mem ((p:ℚ_[p])^n)⁻¹ w.property)
    refine ⟨⟨v,hv⟩,?_⟩
    change F p ((u p)^n * v) = _
    rw [map_mul,e,scalar_u,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (pow_ne_zero _ (ne p))]
  choose f b using back
  let w : ℕ → V := Nat.rec ⟨x,hx⟩ (fun _ => f)
  have claim m : ∃ a, ofPlus p a = (u p)^n * (w m).val := c _ (w m).property
  choose a e using claim
  have orbit m : Fplus p (a (m+1)) = a m := ofPlus_injective p (by
    rw [← F_ofPlus,e,e]; exact b (w m))
  obtain ⟨z,eq⟩ := extend (p:=p) (fun m => (a m).val)
    (fun m => congrArg Subtype.val (orbit m))
  have eq' : full p z = a 0 := Subtype.ext eq
  have im : compare p (BCris.ofPlus p z) = (u p)^n * x := by
    rw [← full_eq,eq',e]
    rfl
  obtain ⟨q,hq⟩ := ((BCris.isUnit_t p).pow n).exists_left_inv
  exact ⟨q*BCris.ofPlus p z,show compare p _ = x by
    rw [map_mul,im,←mul_assoc,u,←map_pow,←map_mul,hq,map_one,one_mul]⟩
