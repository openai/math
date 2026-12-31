module

public import OAI.NumberTheory.Langlands.WD.TopBasic
public import OAI.NumberTheory.Langlands.FRep.FRepClass

/-!
# Primitive decomposition of the grades
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

open Function

section
variable (m : ℕ)

def kerToFil : (D.kerPowRep (m+1)).Hom (D.filRep m) :=
  D.r.inclusion (D.kerPow_le_filSub (by omega))

/-- Primitive part of grade m, identified with `D.top m`. -/
def primitive : (D.top m).Hom (D.gr m) :=
  descend _ (D.mkTop_surjective m) ((D.mkGr m).comp (D.kerToFil m))
    fun x hx => (D.mkGr_eq_zero (D.kerToFil m x)).mpr ((D.mkTop_eq_zero x).mp hx)

@[simp] theorem primitive_mkTop (x : D.kerPowRep (m+1)) :
    D.primitive m (D.mkTop m x) = D.mkGr m (D.kerToFil m x) :=
  descend_apply _ _ _ _ _

theorem primitive_injective : Injective (D.primitive m) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := D.mkTop_surjective m x
  rw [primitive_mkTop, mkGr_eq_zero, mkTop_eq_zero]
  exact id

theorem embeds_top : (D.top m).Embeds (D.gr m) :=
  ⟨_, D.primitive_injective m⟩

theorem mem_range_primitive {j : ℤ} (h : j = m - 2*↑(m+1 : ℕ)) (x : D.gr m) :
    x ∈ Set.range (D.primitive m) ↔ D.grMonodromy (m+1) h x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := D.mkTop_surjective m y
    rw [primitive_mkTop, grMonodromy_apply, mkGr_eq_zero, filMonodromy_val]
    rw [show (D.N ^ (m+1)) (D.kerToFil m y).val = 0 from y.property]
    exact zero_mem _
  · obtain ⟨x, rfl⟩ := D.mkGr_surjective m x
    rw [grMonodromy_apply, mkGr_eq_zero, filMonodromy_val,
      show j-1 = m-1 - 2*↑(m+1 : ℕ) by omega, fil_eq, ← Jordan.map_fil (by omega)]
    rintro ⟨y, hy, he⟩
    let z : D.kerPowRep (m+1) := ⟨x.val - y, by
      exact (D.mem_kerPow).mpr (by rw [map_sub, he, sub_self])⟩
    refine ⟨D.mkTop m z, ?_⟩
    rw [primitive_mkTop, eq_comm, mkGr_eq]
    change x.val - (x.val - y) ∈ _
    rwa [sub_sub_cancel]

omit [CharZero k] [TopologicalSpace W] [WeilDegree W] in
/-- Build a biproduct using an additive map with prescribed kernel. -/
theorem iso_prod_of_ker {X Y Z : FRep k W} {T : Type} [AddCommGroup T]
    {P : Type} [FunLike P Z T] [AddMonoidHomClass P Z T]
    (u : X.Hom Z) (v : Y.Hom Z) (p : P)
    (hu : Injective u) (hp : ∀ z, z ∈ Set.range u ↔ p z = 0)
    (hv : Bijective fun y => p (v y)) :
    Z.Iso (X.prod Y) := by
  have hpu (x : X) : p (u x) = 0 :=
    (hp _).mp ⟨_, rfl⟩
  let f : (X.prod Y).Hom Z := u.comp (X.fst Y) + v.comp (X.snd Y)
  refine FRep.Iso.symm ⟨f.ofBijective ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ (h : u x + v y = u x' + v y')
    have he := congrArg p h
    rw [map_add, map_add, hpu, hpu, zero_add, zero_add] at he
    have : y = y' := hv.1 he
    subst y'
    exact Prod.ext (hu (add_right_cancel h)) rfl
  · intro z
    obtain ⟨y, hy⟩ := hv.2 (p z)
    have he : p (z - v y) = 0 := by rw [map_sub, ← hy, sub_self]
    obtain ⟨x, hx⟩ := (hp _).mpr he
    exact ⟨(x,y), eq_sub_iff_add_eq.mp hx⟩

theorem grMonodromy_comp {i j s : ℤ} (a b c : ℕ)
    (ha : s = j - 2*a) (hb : j = i - 2*b) (hc : s = i - 2*c) (x : D.gr i) :
    D.grMonodromy a ha (D.grMonodromy b hb x) = D.grMonodromy c hc x := by
  obtain ⟨x, rfl⟩ := D.mkGr_surjective i x
  rw [grMonodromy_apply _ b, grMonodromy_apply, grMonodromy_apply]
  apply congrArg
  apply Subtype.ext
  rw [filMonodromy_val, filMonodromy_val, filMonodromy_val, ← Module.End.mul_apply,
    ← pow_add, show a + b = c by omega]

/-- Recursive primitive decomposition. -/
theorem gr_step :
    (D.gr m).Iso ((D.top m).prod ((D.gr ↑(m+2 : ℕ)).tateWeil 1)) := by
  rw [← Nat.cast_one (R := ℤ)]
  have hi : (m : ℤ) = ↑(m+2 : ℕ) - 2*↑(1 : ℕ) := by omega
  have hj : -↑(m+2 : ℕ) = (m : ℤ) - 2*↑(m+1 : ℕ) := by omega
  have hk : -↑(m+2 : ℕ) = (↑(m+2 : ℕ) : ℤ) - 2*↑(m+2 : ℕ) := by omega
  refine iso_prod_of_ker _ (D.grMonodromy 1 hi) (D.grMonodromy (m+1) hj)
    (D.primitive_injective m) (D.mem_range_primitive m hj) ?_
  simp_rw [D.grMonodromy_comp (m+1) 1 (m+2) hj hi hk]
  exact ⟨D.grMonodromy_injective _ hk le_rfl, D.grMonodromy_surjective _ hk le_rfl⟩

end

theorem Hom.mapGr_primitive {A B : WD k W} (f : A.Hom B) (m : ℕ) (x : A.top m) :
    f.mapGr m (A.primitive m x) = B.primitive m (f.mapTop m x) := by
  obtain ⟨x, rfl⟩ := A.mkTop_surjective m x
  rw [mapTop_apply, primitive_mkTop, primitive_mkTop, mapGr_apply]
  rfl

theorem dim_gr_of_pow {b : ℕ} {j : ℤ} (hb : D.N ^ b = 0) (hj : (b : ℤ) ≤ |j|) :
    (D.gr j).dim = 0 := by
  rw [dim_gr_eq_zero]
  refine Subrepresentation.ext ?_
  change Jordan.fil D.N j = Jordan.fil D.N (j-1)
  rcases le_abs.mp hj with h | h
  · rw [Jordan.fil_high hb (by omega), Jordan.fil_high hb (by omega)]
  · rw [Jordan.fil_low hb (by omega), Jordan.fil_low hb (by omega)]

/-- Grade j occurs in a string of length m+1. -/
def HasGrade (m : ℕ) (j : ℤ) : Prop :=
  -m ≤ j ∧ j ≤ m ∧ (↑m-j)%2 = 0

instance (m : ℕ) (j : ℤ) : Decidable (HasGrade m j) := by
  unfold HasGrade; infer_instance

/-- Relevant length indices below b. -/
def gradeLengths (b : ℕ) (j : ℤ) : Finset ℕ :=
  (Finset.range b).filter fun m => HasGrade m j

@[simp] theorem mem_gradeLengths {b m : ℕ} {j : ℤ} :
    m ∈ gradeLengths b j ↔ m < b ∧ HasGrade m j := by simp [gradeLengths]

theorem hasGrade_iff {m : ℕ} {j : ℤ} :
    HasGrade m j ↔ ∃ i : Fin (m+1), j = m - 2 * i.val := by
  unfold HasGrade
  constructor
  · exact fun h => ⟨⟨((m-j)/2).toNat, by omega⟩, by simp; omega⟩
  · rintro ⟨i, rfl⟩; omega

@[simp] theorem hasGrade_self (m : ℕ) : HasGrade m m := by unfold HasGrade; omega

@[simp] theorem hasGrade_neg {m : ℕ} {j : ℤ} : HasGrade m (-j) ↔ HasGrade m j := by
  unfold HasGrade; omega

@[simp] theorem gradeLengths_neg (b : ℕ) (j : ℤ) :
    gradeLengths b (-j) = gradeLengths b j := by
  ext; simp

private theorem gr_sum_aux {b : ℕ} (hb : D.N ^ b = 0) (m : ℕ) (a : ℤ) :
    ((D.gr m).tateWeil a).cl =
      ∑ r ∈ gradeLengths b m, ((D.top r).tateWeil ((↑r - ↑m)/2 + a)).cl := by
  induction hm : b - m using Nat.strong_induction_on generalizing m a with
  | h n ih =>
    rcases le_or_gt b m with h | h
    · have h0 : gradeLengths b m = ∅ := by
        ext; simp [HasGrade]; omega
      rw [h0, Finset.sum_empty, ← FRep.Class.dim_eq_zero]
      rw [FRep.Class.dim_cl, FRep.dim_tateWeil]
      exact D.dim_gr_of_pow hb (by simpa)
    have hs : gradeLengths b m = insert m (gradeLengths b ↑(m+2 : ℕ)) := by
      ext; simp [HasGrade]; omega
    rw [hs, Finset.sum_insert (by simp [HasGrade]), sub_self, Int.zero_ediv, zero_add,
      ((D.gr_step m).tateWeil a).cl, FRep.tateWeil_prod, FRep.cl_prod,
      FRep.tateWeil_tateWeil, ih _ (by omega) (m+2) _ rfl]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
    rw [show ((r : ℤ) - ↑(m+2 : ℕ))/2 + (1+a) = (↑r - ↑m)/2 + a by omega]

theorem gr_sum {b : ℕ} (hb : D.N ^ b = 0) (j : ℤ) :
    (D.gr j).cl = ∑ r ∈ gradeLengths b j, ((D.top r).tateWeil ((↑r-j)/2)).cl := by
  rcases le_total 0 j with hj | hj
  · lift j to ℕ using hj
    simpa using D.gr_sum_aux hb j 0
  · let m := (-j).toNat
    rw [show j = -m by omega, gradeLengths_neg, (D.gr_neg _).cl, gr_sum_aux D hb]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show ((r : ℤ) - -↑m)/2 = (↑r - ↑m)/2 + ↑m by omega]

/-- Grade decomposition by primitive quotients. -/
theorem gr_iso {b : ℕ} (hb : D.N ^ b = 0) (j : ℤ) :
    (D.gr j).Iso (FRep.pi fun r : gradeLengths b j => (D.top r).tateWeil ((r.val-j)/2)) := by
  rw [← FRep.cl_eq_iff, D.gr_sum hb, FRep.cl_pi]
  exact (Finset.sum_attach _ (fun r => ((D.top r).tateWeil ((r-j)/2)).cl)).symm

theorem dim_gr {b : ℕ} (hb : D.N ^ b = 0) (j : ℤ) :
    (D.gr j).dim = ∑ r ∈ gradeLengths b j, (D.top r).dim := by
  simpa using congrArg FRep.Class.dim (D.gr_sum hb j)

theorem embeds_gr {m : ℕ} {j : ℤ} (h : HasGrade m j) :
    ((D.top m).tateWeil ((↑m-j)/2)).Embeds (D.gr j) := by
  obtain ⟨i, rfl⟩ := hasGrade_iff.mp h
  rw [show ((m : ℤ) - (m - 2*i.val))/2 = i.val by omega]
  have hi : ((D.top m).tateWeil i.val).Embeds ((D.gr m).tateWeil i.val) :=
    ⟨(D.primitive m).tateWeil i.val, D.primitive_injective m⟩
  exact hi.trans ⟨_, D.grMonodromy_injective i.val rfl (by omega)⟩

theorem N_pow_eq_zero_iff_gr (n : ℕ) :
    D.N ^ n = 0 ↔ ∀ j : ℤ, (n : ℤ) ≤ |j| → (D.gr j).dim = 0 := by
  refine ⟨fun h _ => D.dim_gr_of_pow h, fun h => D.N_pow_eq_zero_iff.mpr fun m hm => ?_⟩
  have := (D.embeds_top m).isSubquotient.dim_le
  rw [h m (by simpa)] at this
  omega

end OAI.NumberTheory.Langlands.WD
