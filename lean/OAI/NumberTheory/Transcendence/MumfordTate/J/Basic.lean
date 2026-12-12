module

public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective

variable {n : Type}

structure Model (n : Type) where
  eqns : List (MvPolynomial (Bool × n × n) ℤ)

namespace Model

instance [ERep n] : ERep (Model n) := .via eqns

variable [DecidableEq n] [Fintype n] (G : Model n)
variable {R S : Type} [CommRing R] [CommRing S]

variable (R) in
def pts : Set (GL n R) :=
  { x | ∀ p ∈ G.eqns, MvPolynomial.aeval (glEntries x) p = 0 }

variable (R) in
def group : Subgroup (GL n R) :=
  Subgroup.closure (G.pts R)

variable (R) in
structure IsGroup : Prop where
  one_mem : 1 ∈ G.pts R
  mul_mem ⦃x y⦄ : x ∈ G.pts R → y ∈ G.pts R → x * y ∈ G.pts R
  inv_mem ⦃x⦄ : x ∈ G.pts R → x⁻¹ ∈ G.pts R

structure Good : Prop where
  isGroup : G.IsGroup ℂ
  connected : ZConnected (G.pts ℂ)

/-- Optionally: equations generating the relations ideal rationally. -/
def Reduced : Prop :=
  Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' {p | p ∈ G.eqns}) =
    GLRelations ℚ (G.pts ℂ)

lemma mem_pts {x : GL n R} : x ∈ G.pts R ↔
    ∀ p ∈ G.eqns, MvPolynomial.aeval (glEntries x) p = 0 := Iff.rfl

lemma map_mem (f : R →+* S) {x} (hx : x ∈ G.pts R) :
    GeneralLinearGroup.map f x ∈ G.pts S := by
  intro p hp
  rw [aeval_glEntries_map_int, hx p hp, map_zero]

lemma map_mem_iff (f : R →+* S) (hf : Function.Injective f) {x} :
    GeneralLinearGroup.map f x ∈ G.pts S ↔ x ∈ G.pts R :=
  ⟨fun hx p hp ↦ hf (by rw [← aeval_glEntries_map_int, hx p hp, map_zero]), G.map_mem f⟩

lemma pts_subset : G.pts R ⊆ G.group R :=
  Subgroup.subset_closure

lemma isGroup_of_eq (H : Subgroup (GL n R)) (h : G.pts R = H) : G.IsGroup R where
  one_mem := h.symm ▸ H.one_mem
  mul_mem x y := by rw [h]; exact H.mul_mem
  inv_mem x := by rw [h]; exact H.inv_mem

lemma zClosed : ZClosed (G.pts ℂ) := by
  simp only [pts, Set.ofPred_forall]
  exact zClosed_iInter (fun p => zClosed_iInter (fun _ =>
    (regular_glEntries.mv_aeval p).zClosed_eq_zero))

lemma definedOver : DefinedOver ℚ (G.pts ℂ) := by
  intro σ _ x hx
  rw [twist_gl_eq_map]
  exact G.map_mem _ hx

variable {G}

lemma IsGroup.of_injective (h : G.IsGroup S) (f : R →+* S) (hf : Function.Injective f) :
    G.IsGroup R where
  one_mem := by rw [← G.map_mem_iff f hf, map_one]; exact h.one_mem
  mul_mem x y := by
    rw [← G.map_mem_iff f hf, ← G.map_mem_iff f hf, ← G.map_mem_iff f hf, map_mul]
    exact fun ha ↦ h.mul_mem ha
  inv_mem x := by rw [← G.map_mem_iff f hf, ← G.map_mem_iff f hf, map_inv]; exact fun ha ↦ h.inv_mem ha

lemma IsGroup.mem (h : G.IsGroup R) {x} : x ∈ G.group R ↔ x ∈ G.pts R := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ G.pts_subset hx⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact h.one_mem
  | mul x y _ _ hx hy => exact h.mul_mem hx hy
  | inv x _ hx => exact h.inv_mem hx

lemma IsGroup.coe (h : G.IsGroup R) : (G.group R : Set (GL n R)) = G.pts R :=
  Set.ext (fun _ ↦ h.mem)

lemma IsGroup.closed (h : G.IsGroup ℂ) : ZClosed (G.group ℂ : Set (GL n ℂ)) :=
  h.coe.symm ▸ G.zClosed

lemma IsGroup.definedOver (h : G.IsGroup ℂ) : DefinedOver ℚ (G.group ℂ : Set (GL n ℂ)) :=
  h.coe.symm ▸ G.definedOver

end Model

structure Cover (G : Model n) where
  m : ℕ
  H : Model (Fin m)
  loc : n → Fin m

namespace Cover

variable {G : Model n}

instance [ERep n] : ERep (Cover G) where
  task c := getE c.m ∧ₑ getE c.H ∧ₑ getE c.loc

variable [DecidableEq n] [Fintype n] (c : Cover G)
variable {R S : Type} [CommRing R] [CommRing S]

structure MapsTo (y : GL (Fin c.m) R) (x : GL n R) : Prop where
  val : x.val = y.val.submatrix c.loc c.loc
  inv : (x⁻¹).val = (y⁻¹).val.submatrix c.loc c.loc

/-- Projection (or 1 if invalid). -/
def q (y : GL (Fin c.m) R) : GL n R :=
  open Classical in
  if h : ∃ x, c.MapsTo y x then h.choose else 1

variable (R) in
structure IsHom : Prop where
  source : c.H.IsGroup R
  target : G.IsGroup R
  mapsTo ⦃y⦄ : y ∈ c.H.pts R → c.MapsTo y (c.q y)
  q_mem ⦃y⦄ : y ∈ c.H.pts R → c.q y ∈ G.pts R
  q_mul ⦃y z⦄ : y ∈ c.H.pts R → z ∈ c.H.pts R → c.q (y*z) = c.q y * c.q z

variable (R)

def star : Set (GL n R) := c.q '' c.H.pts R

def Z : Set (GL (Fin c.m) R) :=
  { y | y ∈ c.H.pts R ∧ c.q y = 1 }

structure Isogeny : Prop extends c.IsHom R where
  surj : Set.SurjOn c.q (c.H.pts R) (G.pts R)
  finite : (c.Z R).Finite
  central ⦃z y⦄ : z ∈ c.Z R → y ∈ c.H.pts R → Commute z y

structure Good : Prop where
  downstairs : G.Good
  upstairs : c.H.Good
  iso : c.Isogeny ℂ

variable {R c} {y : GL (Fin c.m) R} {x : GL n R}

lemma MapsTo.unique (h : c.MapsTo y x) {z} (g : c.MapsTo y z) : x = z :=
  Units.ext (h.val.trans g.val.symm)

lemma MapsTo.q_eq (h : c.MapsTo y x) : c.q y = x := by
  unfold q
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨_,h⟩)

lemma MapsTo.inverse (h : c.MapsTo y x) : c.MapsTo (y⁻¹) (x⁻¹) :=
  ⟨h.inv, by simpa using h.val⟩

lemma MapsTo.map (h : c.MapsTo y x) (f : R →+* S) :
    c.MapsTo (GeneralLinearGroup.map f y) (GeneralLinearGroup.map f x) where
  val := show x.val.map f = _ by rw [h.val]; rfl
  inv := show (x⁻¹).val.map f = _ by rw [h.inv]; rfl

lemma mapsTo_of_map (f : R →+* S) (hf : Function.Injective f) {u}
    (h : c.MapsTo (GeneralLinearGroup.map f y) u) :
    c.MapsTo y (c.q y) := by
  let a := y.val.submatrix c.loc c.loc
  let b := (y⁻¹).val.submatrix c.loc c.loc
  have ha : a.map f = u.val := h.val.symm
  have hb : b.map f = (u⁻¹).val := h.inv.symm
  have hab : a*b = 1 := Matrix.map_injective hf (by
    beta_reduce
    rw [Matrix.map_mul, ha, hb, Matrix.map_one _ f.map_zero f.map_one, Units.mul_inv])
  have hba : b*a = 1 := Matrix.map_injective hf (by
    beta_reduce
    rw [Matrix.map_mul, ha, hb, Matrix.map_one _ f.map_zero f.map_one, Units.inv_mul])
  have e : c.MapsTo y ⟨a,b,hab,hba⟩ := ⟨rfl,rfl⟩
  rw [e.q_eq]
  exact e

namespace IsHom

variable (h : c.IsHom R)
include h

lemma q_map (f : R →+* S) (hy : y ∈ c.H.pts R) :
    c.q (GeneralLinearGroup.map f y) = GeneralLinearGroup.map f (c.q y) :=
  ((h.mapsTo hy).map f).q_eq

lemma q_one : c.q (1 : GL (Fin c.m) R) = 1 :=
  by simpa using (h.q_mul h.source.one_mem h.source.one_mem).symm

lemma q_inv (hy : y ∈ c.H.pts R) : c.q (y⁻¹) = (c.q y)⁻¹ :=
  (h.mapsTo hy).inverse.q_eq

lemma map_mem_Z (f : R →+* S) (hy : y ∈ c.Z R) :
    GeneralLinearGroup.map f y ∈ c.Z S :=
  ⟨c.H.map_mem f hy.1, by rw [h.q_map f hy.1, hy.2, map_one]⟩

lemma map_mem_Z_iff (f : R →+* S) (hf : Function.Injective f) :
    GeneralLinearGroup.map f y ∈ c.Z S ↔ y ∈ c.Z R := by
  refine ⟨fun ⟨h₁,h₂⟩ ↦ ?_, h.map_mem_Z f⟩
  have hy := (c.H.map_mem_iff f hf).mp h₁
  refine ⟨hy, ?_⟩
  apply show Function.Injective (GeneralLinearGroup.map (n := n) f)
    from Units.map_injective (Matrix.map_injective hf)
  rw [map_one, ← h.q_map f hy, h₂]

def hom : c.H.group R →* G.group R where
  toFun u := ⟨c.q u, h.target.mem.mpr (h.q_mem (h.source.mem.mp u.prop))⟩
  map_one' := Subtype.ext h.q_one
  map_mul' u v :=
    Subtype.ext (h.q_mul (h.source.mem.mp u.prop) (h.source.mem.mp v.prop))

lemma hom_val (u) : (h.hom u).val = c.q u := rfl

lemma star_subset : c.star R ⊆ G.pts R :=
  Set.image_subset_iff.mpr (fun _ hy => h.q_mem hy)

omit h

lemma regular_q (h : c.IsHom ℂ) : Regular (fun y : c.H.group ℂ => c.q y.val) := by
  apply regular_units_iff.mpr
  constructor
  · exact (show Regular (fun y : c.H.group ℂ =>
      y.val.val.submatrix c.loc c.loc) from by fun_prop).congr
      (fun y ↦ (h.mapsTo (h.source.mem.mp y.prop)).val.symm)
  · exact (show Regular (fun y : c.H.group ℂ =>
      (y.val⁻¹).val.submatrix c.loc c.loc) from by fun_prop).congr
      (fun y ↦ (h.mapsTo (h.source.mem.mp y.prop)).inv.symm)

lemma regular (h : c.IsHom ℂ) : Regular h.hom :=
  h.regular_q.subtype_mk _

lemma of_injective (h : c.IsHom S) (f : R →+* S) (hf : Function.Injective f) :
    c.IsHom R := by
  have ha := h.source.of_injective f hf
  have hm {y} (hy : y ∈ c.H.pts R) : c.MapsTo y (c.q y) :=
    mapsTo_of_map f hf (h.mapsTo (c.H.map_mem f hy))
  refine ⟨ha, h.target.of_injective f hf, fun _ hy ↦ hm hy, ?_, ?_⟩
  · intro y hy
    rw [← G.map_mem_iff f hf, ← ((hm hy).map f).q_eq]
    exact h.q_mem (c.H.map_mem f hy)
  · intro y z hy hz
    apply show Function.Injective (GeneralLinearGroup.map (n := n) f)
      from Units.map_injective (Matrix.map_injective hf)
    rw [map_mul, ← ((hm hy).map f).q_eq, ← ((hm hz).map f).q_eq,
      ← ((hm (ha.mul_mem hy hz)).map f).q_eq, map_mul]
    exact h.q_mul (c.H.map_mem f hy) (c.H.map_mem f hz)

end IsHom
end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
