module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import OAI.NumberTheory.Transcendence.Groups.Group.Localization
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-! # p-adic reduction for the adelic theorem

`reduce` and `reduceGL` are convenience maps out of the ambient field /
matrix group. On integral values they give the usual residue homomorphisms.
For integral matrix groups we use the predicate `IsInt` on ambient matrices.

As usual with local fields, watch for Algebra non-definally equal diamonds;
we expose ring homs `Zp_Qpbar`, etc., instead of relying on Algebra.
Preferred across J: use `Zp_Qpbar` (not algebraMap) to land in Qpbar;
and use `Zp_kbar` to land in the residue field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Arith.Local IsLocalRing

variable (p : Nat.Primes)

abbrev kbar : Type := res (Qpbar p)

def Zp_Qpbar : ℤ_[p] →+* Qpbar p :=
  (algebraMap ℚ_[p] (Qpbar p)).comp PadicInt.Coe.ringHom

def Zp_kbar : ℤ_[p] →+* kbar p :=
  (ZMod.castHom (dvd_refl p.val) (kbar p)).comp PadicInt.toZMod

def reduce (x : Qpbar p) : kbar p :=
  open Classical in
  if h : ‖x‖ ≤ 1 then residue _ (⟨x,h⟩ : integers (Qpbar p)) else 0

lemma Zp_Qpbar_apply (x : ℤ_[p]) :
    Zp_Qpbar p x = algebraMap ℚ_[p] _ (x : ℚ_[p]) := rfl

lemma Zp_Qpbar_injective : Function.Injective (Zp_Qpbar p) :=
  (algebraMap ℚ_[p] (Qpbar p)).injective.comp (fun _ _ h ↦ PadicInt.ext h)

lemma subtype_algebraMap_int :
    (integers (Qpbar p)).subtype.comp (algebraMap ℤ_[p] _) = Zp_Qpbar p :=
  RingHom.ext (fun x ↦ coe_algebraMap_zp_integers p x)

lemma Zp_charP_unique {R : Type*} [Semiring R] [CharP R p.val]
    (f g : ℤ_[p] →+* R) : f = g := by
  refine RingHom.ext (fun x ↦ ?_)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 x)
  rw [sub_eq_iff_eq_add.mp hy]
  simp [CharP.cast_eq_zero]

lemma residue_algebraMap_int :
    (residue (integers (Qpbar p))).comp (algebraMap ℤ_[p] _) = Zp_kbar p :=
  Zp_charP_unique p _ _

@[simp]
lemma reduce_coe (x : integers (Qpbar p)) : reduce p x = residue _ x :=
  dite_eq_left x.prop

lemma reduce_Zp_Qpbar (x : ℤ_[p]) :
    reduce p (Zp_Qpbar p x) = Zp_kbar p x := by
  rw [← subtype_algebraMap_int, ← residue_algebraMap_int]
  exact reduce_coe p (algebraMap _ _ x)

@[simp]
lemma reduce_zero : reduce p 0 = 0 := (reduce_coe p 0).trans (map_zero _)

@[simp]
lemma reduce_one : reduce p 1 = 1 := (reduce_coe p 1).trans (map_one _)

lemma reduce_subtype (x : integers (Qpbar p)) :
    reduce p ((integers (Qpbar p)).subtype x) = residue _ x :=
  reduce_coe p x

variable {p} {x y : Qpbar p}

lemma reduce_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    reduce p (x+y) = reduce p x + reduce p y := by
  lift x to integers (Qpbar p) using hx
  lift y to integers (Qpbar p) using hy
  rw [reduce_coe, reduce_coe, ← map_add]
  exact reduce_coe p (x+y)

lemma reduce_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    reduce p (x-y) = reduce p x - reduce p y := by
  lift x to integers (Qpbar p) using hx
  lift y to integers (Qpbar p) using hy
  rw [reduce_coe, reduce_coe, ← map_sub]
  exact reduce_coe p (x-y)

lemma reduce_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    reduce p (x*y) = reduce p x * reduce p y := by
  lift x to integers (Qpbar p) using hx
  lift y to integers (Qpbar p) using hy
  rw [reduce_coe, reduce_coe, ← map_mul]
  exact reduce_coe p (x*y)

lemma reduce_eq_iff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    reduce p x = reduce p y ↔ ‖x-y‖ < 1 := by
  lift x to integers (Qpbar p) using hx
  lift y to integers (Qpbar p) using hy
  rw [reduce_coe, reduce_coe]
  exact residue_eq_iff_norm

lemma reduce_gal (g : GQp p) (x : Qpbar p) :
    reduce p (g x) = g • reduce p x := by
  by_cases h : ‖x‖ ≤ 1
  · lift x to integers (Qpbar p) using h
    rw [reduce_coe, ← ResidueField.residue_smul]
    exact reduce_coe p (g • x)
  · rw [reduce, reduce, dite_eq_right (by simpa using h), dite_eq_right h, smul_zero]

variable {n : Type} [DecidableEq n] [Fintype n]

variable (p) in
def integralGroup : Subgroup (GL n (Qpbar p)) :=
  (GeneralLinearGroup.map (integers (Qpbar p)).subtype).range

variable (p) in
def reduceGL : GL n (Qpbar p) → GL n (kbar p) :=
  (GeneralLinearGroup.map (residue (integers (Qpbar p)))) ∘
    Function.invFun (GeneralLinearGroup.map (integers (Qpbar p)).subtype)

def IsInt (u : GL n (Qpbar p)) : Prop :=
  u ∈ integralGroup p

lemma GLmap_injective {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) :
    Function.Injective (GeneralLinearGroup.map (n := n) f) :=
  Units.map_injective (Matrix.map_injective hf)

lemma glEntries_ext {R : Type} [CommRing R] {u v : GL n R}
    (h : ∀ i, glEntries u i = glEntries v i) : u = v :=
  Units.ext (Matrix.ext (fun i j => h (false,i,j)))

variable {u v : GL n (Qpbar p)}

lemma isInt_iff : IsInt u ↔ ∀ i, ‖glEntries u i‖ ≤ 1 := by
  constructor
  · rintro ⟨u,rfl⟩ i
    rw [glEntries_map]
    exact (glEntries u i).prop
  · intro h
    exact exists_GL_map _ Subtype.val_injective u fun i => ⟨⟨_,h i⟩,rfl⟩

lemma IsInt.norm_le (h : IsInt u) : ∀ i, ‖glEntries u i‖ ≤ 1 := isInt_iff.mp h

lemma isInt_one : IsInt (1 : GL n (Qpbar p)) := (integralGroup p).one_mem

lemma IsInt.mul (h : IsInt u) (h' : IsInt v) : IsInt (u*v) :=
  (integralGroup p).mul_mem h h'

lemma IsInt.inv (h : IsInt u) : IsInt u⁻¹ := (integralGroup p).inv_mem h

variable (p)

lemma reduceGL_subtype (u : GL n (integers (Qpbar p))) :
    reduceGL p (GeneralLinearGroup.map (integers (Qpbar p)).subtype u) =
      GeneralLinearGroup.map (residue _) u := by
  unfold reduceGL
  rw [Function.comp_apply, Function.leftInverse_invFun
      (GLmap_injective _ Subtype.val_injective) u]

@[simp]
lemma reduceGL_one : reduceGL p (1 : GL n (Qpbar p)) = 1 := by
  simpa using reduceGL_subtype (n := n) p 1

lemma isInt_Zp_Qpbar (u : GL n ℤ_[p]) :
    IsInt (GeneralLinearGroup.map (Zp_Qpbar p) u) := by
  rw [← subtype_algebraMap_int, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  exact ⟨_,rfl⟩

lemma reduceGL_Zp_Qpbar (u : GL n ℤ_[p]) :
    reduceGL p (GeneralLinearGroup.map (Zp_Qpbar p) u) =
      GeneralLinearGroup.map (Zp_kbar p) u := by
  rw [← subtype_algebraMap_int, GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    ← residue_algebraMap_int, GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    reduceGL_subtype]

variable {p}

lemma reduceGL_mul (h : IsInt u) (h' : IsInt v) :
    reduceGL p (u*v) = reduceGL p u * reduceGL p v := by
  rcases h with ⟨u,rfl⟩
  rcases h' with ⟨v,rfl⟩
  rw [← map_mul, reduceGL_subtype, reduceGL_subtype, reduceGL_subtype, map_mul]

lemma reduceGL_inv (h : IsInt u) :
    reduceGL p (u⁻¹) = (reduceGL p u)⁻¹ := by
  rcases h with ⟨u,rfl⟩
  rw [← map_inv, reduceGL_subtype, reduceGL_subtype, map_inv]

lemma glEntries_reduceGL (h : IsInt u) (i) :
    glEntries (reduceGL p u) i = reduce p (glEntries u i) := by
  rcases h with ⟨u,rfl⟩
  rw [reduceGL_subtype, glEntries_map, glEntries_map, Function.comp_apply, Function.comp_apply,
    reduce_subtype]

lemma IsInt.gal (h : IsInt u) (g : GQp p) : IsInt (GeneralLinearGroup.map (g : Qpbar p →+* Qpbar p) u) := by
  refine isInt_iff.mpr (fun i ↦ ?_)
  rw [glEntries_map, Function.comp_apply]
  simpa using h.norm_le i

lemma reduceGL_gal (g : GQp p) (h : IsInt u) :
    reduceGL p (GeneralLinearGroup.map (g : Qpbar p →+* Qpbar p) u) =
      GeneralLinearGroup.map (MulSemiringAction.toRingHom _ _ g) (reduceGL p u) := by
  apply glEntries_ext
  intro i
  rw [glEntries_reduceGL (h.gal g), glEntries_map, glEntries_map, Function.comp_apply,
    Function.comp_apply, glEntries_reduceGL h]
  exact reduce_gal g (glEntries u i)

lemma reduceGL_frob {g : GQp p} (hg : IsGeoFrob g p.val) (h : IsInt u) :
    reduceGL p (GeneralLinearGroup.map (↑(g⁻¹) : Qpbar p →+* Qpbar p) u) =
      GeneralLinearGroup.map (frobenius _ p.val) (reduceGL p u) := by
  rw [reduceGL_gal _ h]
  congr 2
  exact RingHom.ext hg.inv_res

lemma reduceGL_inertia {g : GQp p} (hg : g ∈ inertia p) (h : IsInt u) :
    reduceGL p (GeneralLinearGroup.map (g : Qpbar p →+* Qpbar p) u) = reduceGL p u := by
  rw [reduceGL_gal _ h]
  apply glEntries_ext
  intro i
  rw [glEntries_map]
  exact mem_inertia.mp hg _

variable (G : Model n)

lemma Model.reduceGL_mem (hi : IsInt u) (h : u ∈ G.pts (Qpbar p)) :
    reduceGL p u ∈ G.pts (kbar p) := by
  rcases hi with ⟨u,rfl⟩
  rw [G.map_mem_iff _ Subtype.val_injective] at h
  rw [reduceGL_subtype]
  exact G.map_mem _ h

variable {G} {c : Cover G} {y : GL (Fin c.m) (Qpbar p)}

namespace Cover.IsHom

lemma int_q (hc : c.IsHom (Qpbar p)) (hi : IsInt y) (hy : y ∈ c.H.pts (Qpbar p)) :
    IsInt (c.q y) := by
  rcases hi with ⟨y,rfl⟩
  rw [c.H.map_mem_iff _ Subtype.val_injective] at hy
  exact ⟨c.q y,
    ((hc.of_injective (integers (Qpbar p)).subtype Subtype.val_injective).q_map _ hy).symm⟩

lemma q_reduceGL (hc : c.IsHom (Qpbar p)) (hi : IsInt y) (hy : y ∈ c.H.pts (Qpbar p)) :
    c.q (reduceGL p y) = reduceGL p (c.q y) := by
  rcases hi with ⟨y,rfl⟩
  rw [c.H.map_mem_iff _ Subtype.val_injective] at hy
  have h := hc.of_injective (integers (Qpbar p)).subtype Subtype.val_injective
  rw [h.q_map _ hy, reduceGL_subtype, reduceGL_subtype, h.q_map _ hy]

end Cover.IsHom

variable (p)

def stdEmbBar : Qpbar p →+* ℂ :=
  letI := (stdEmb p.val).toAlgebra
  (IsAlgClosed.lift (R := ℚ_[p])).toRingHom

lemma stdEmbBar_algebraMap (x : ℚ_[p]) :
    stdEmbBar p (algebraMap ℚ_[p] (Qpbar p) x) = stdEmb p x :=
  letI := (stdEmb p.val).toAlgebra
  (IsAlgClosed.lift (M := ℂ) (R := ℚ_[p]) (S := Qpbar p)).commutes x

lemma stdEmbBar_Zp_Qpbar :
    (stdEmbBar p).comp (Zp_Qpbar p) = stdEmbInt p.val :=
  RingHom.ext (fun x ↦ stdEmbBar_algebraMap p x)

namespace Model.Good

lemma isGroup_Qpbar (h : G.Good) : G.IsGroup (Qpbar p) :=
  h.isGroup.of_injective _ (stdEmbBar p).injective

lemma isGroup_Qp (h : G.Good) : G.IsGroup ℚ_[p] :=
  h.isGroup.of_injective _ (stdEmb p).injective

lemma isGroup_Zp (h : G.Good) : G.IsGroup ℤ_[p] :=
  h.isGroup.of_injective _ (stdEmbInt_injective p)

lemma isGroup_qbar (h : G.Good) : G.IsGroup qbar :=
  h.isGroup.of_injective _ (algebraMap qbar ℂ).injective

end Model.Good

namespace Cover.Good

lemma isHom_Qpbar (h : c.Good) : c.IsHom (Qpbar p) :=
  h.iso.of_injective _ (stdEmbBar p).injective

lemma isHom_Qp (h : c.Good) : c.IsHom ℚ_[p] :=
  h.iso.of_injective _ (stdEmb p).injective

lemma isHom_Zp (h : c.Good) : c.IsHom ℤ_[p] :=
  h.iso.of_injective _ (stdEmbInt_injective p)

lemma isHom_qbar (h : c.Good) : c.IsHom qbar :=
  h.iso.of_injective _ (algebraMap qbar ℂ).injective

end Cover.Good

end OAI.NumberTheory.Transcendence.MumfordTate.J
