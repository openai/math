module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.AtlasProof

/-!
# Applying the two-chart model to P(free rank two)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

namespace Dial

open Space Module QC Line

variable {A B C : CommAlgCat.{0} k} {M : QC (Spec A)}

abbrev Ports (M : QC (Spec A)) :=
  Basis Bool A (M.obj (show (Spec A).obj A from 𝟙 A))

namespace Ports

variable (b : Ports M)

def basis (x : Spec A B) : Basis Bool B (M.obj x) :=
  (M.isBC x (x := 𝟙 A) rfl).basis b

lemma basis_apply (x : Spec A B) (i) : b.basis x i = M.map x rfl (b i) :=
  IsBC.basis_apply (M.isBC x rfl) b i

def light (y : ProjB M B) (i : Bool) :=
  button y (b.basis y.base i)

lemma light_map {y : ProjB M B} {z : ProjB M C} (φ : B ⟶ C)
    (h : (ProjB M).map φ y = z) (i) :
    (ProjB.O1 M).sheaf.map φ h (b.light y i) = b.light z i := by
  subst z
  unfold light
  rw [← button_map]
  rw [basis_apply, basis_apply]
  congr 1
  exact M.map_map y.base φ rfl rfl (b i)

/-- Witness of being in one chart with parameter t. -/
def Lamp (i : Bool) (y : ProjB M B) (t : B) : Prop :=
  (ProjB.O1 M).IsFrame (b.light y i) ∧
  b.light y (!i) = t • b.light y i


def fuse (i : Bool) (x : Spec A B) (t : B) : M.obj x →ₗ[B] B :=
  (b.basis x).constr B (fun j => if j = i then 1 else t)

lemma lamp_exists (i : Bool) (x : Spec A B) (t : B) :
    ∃ y, y.base = x ∧ b.Lamp i y t := by
  let f := b.fuse i x t
  have hf (j) : f (b.basis x j) = if j = i then 1 else t := by dsimp only [f, fuse]; rw [Basis.constr_basis]
  have hs : Function.Surjective f :=
    fun z => ⟨z • b.basis x i, by simp [hf]⟩
  let u := f.quotKerEquivOfSurjective hs
  let y : ProjB M B := ⟨x, f.ker, (HasRank.self B).equiv u.symm⟩
  let e : (ProjB.O1 M).Frame y := ⟨u⟩
  have he (j) : e.coeff (b.light y j) = if j = i then 1 else t := hf j
  refine ⟨y, rfl, ⟨e, e.coeff_injective (by simp [he])⟩, e.coeff_injective ?_⟩
  rw [Frame.coeff_smul, he, he]
  cases i <;> simp

variable {b} {i : Bool} {y z : ProjB M B} {t s : B}

lemma Lamp.kernel (h : b.Lamp i y t) :
    (b.fuse i y.base t).ker = y.pt.kernel := by
  obtain ⟨e,he⟩ := h.1
  have eq : b.fuse i y.base t = e.coeffL.toLinearMap.comp (button y) := by
    apply (b.basis y.base).ext
    intro j
    rw [fuse, Basis.constr_basis]
    change _ = e.coeff (b.light y j)

    split
    · subst j; rw [← he, e.coeff_vec]
    · have : j = (!i) := by cases j <;> cases i <;> first | rfl | contradiction
      rw [this, h.2, ← he, Frame.coeff_smul]; simp
  rw [eq]
  simp
  exact Grass.ker_q y

lemma Lamp.unique (h : b.Lamp i y t) (h' : b.Lamp i z t)
    (e : y.base = z.base) : y = z := by
  rcases y with ⟨x,p⟩
  rcases z with ⟨x',q⟩
  cases e
  exact congrArg _ (QuotientPoint.ext (h.kernel.symm.trans h'.kernel))

lemma Lamp.map (h : b.Lamp i y t) (φ : B ⟶ C) :
    b.Lamp i ((ProjB M).map φ y) (φ t) := by
  constructor
  · rw [← light_map b φ rfl]
    exact h.1.map φ rfl
  · rw [← light_map b φ rfl, h.2, QC.map_smul', light_map]

lemma Lamp.parameter (h : b.Lamp i y t) (h' : b.Lamp i y s) : t = s := by
  obtain ⟨e,he⟩ := h.1
  have d := congrArg e.coeff (h.2.symm.trans h'.2)
  rw [Frame.coeff_smul, Frame.coeff_smul] at d
  simpa [← he] using d

lemma Lamp.inv (h : b.Lamp false y t) (h' : b.Lamp true y s) : t * s = 1 := by
  have eq : b.light y true = (t * s) • b.light y true :=
    (h.2.trans (congrArg (t • ·) h'.2)).trans (smul_smul ..)
  obtain ⟨e,he⟩ := h'.1
  have d := congrArg e.coeff eq.symm
  rw [Frame.coeff_smul] at d
  simpa [← he] using d

lemma Lamp.flip {u : Bˣ} (h : b.Lamp false y u) :
    b.Lamp true y ↑u⁻¹ := by
  obtain ⟨e,he⟩ := h.1
  have ht : b.light y true = u.val • b.light y false := h.2
  exact ⟨⟨e.scale u, by rw [Frame.vec_scale, he, ht]⟩,
    by rw [ht, smul_smul, Units.inv_mul, one_smul]; rfl⟩

variable (b)

lemma lit (y : ProjB M B) : ZLocal B fun φ =>
    ∃ i t, b.Lamp i ((ProjB M).map φ y) t := by
  refine (local_button y _ (b.basis y.base).span_eq).mono ?_
  rintro C φ ⟨i,h⟩
  let z := (ProjB M).map φ y
  have hi : (ProjB.O1 M).IsFrame (b.light z i) := by
    rw [← light_map b φ rfl, light, ← button_map]
    exact h
  obtain ⟨e,he⟩ := hi
  refine ⟨i, e.coeff (b.light z (!i)), ⟨e,he⟩, ?_⟩
  change b.light z (!i) = _ • b.light z i
  rw [← he, e.coeff_smul_vec]

def post (i : Bool) : ProjB M (Stem A) :=
  (b.lamp_exists i (root A) (tip A)).choose

lemma post_base (i) : (b.post i).base = root A :=
  (b.lamp_exists i _ _).choose_spec.1

lemma post_lamp (i) : b.Lamp i (b.post i) (tip A) :=
  (b.lamp_exists i _ _).choose_spec.2


lemma post_origin (i) (f : Stem A ⟶ B) :
    ((ProjB M).map f (b.post i)).base = root A ≫ f := by
  rw [Grass.base_map, b.post_base]; rfl

lemma lamp_hit (h : b.Lamp i y t) :
    (ProjB M).map (plug y.base t) (b.post i) = y := by
  have d := (b.post_lamp i).map (plug y.base t)
  erw [plug_tip] at d
  exact d.unique h (by erw [b.post_origin, root_plug])

def rotor : Rotor (ProjB M) A where
  proj := Grass.π M 1
  post := b.post
  at_root := b.post_base
  overlap := by
    have q := (b.post_lamp true).map (rev A)
    have p := (b.post_lamp false).map (pos A)
    rw [rev, plug_tip] at q
    rw [pos, plug_tip] at p
    exact q.unique p.flip (by rw [b.post_origin, b.post_origin, root_plug, root_plug])
  same := by
    intro C i f g h
    have d := (b.post_lamp i).map f
    rw [h] at d
    exact stem_ext _ _ (by rw [← b.post_origin i, h, b.post_origin])
      (d.parameter ((b.post_lamp i).map g))
  both := by
    intro C f g h
    have d := (b.post_lamp false).map f
    rw [h] at d
    have hd := d.inv ((b.post_lamp true).map g)
    let z : Cˣ := ⟨_, _, hd, (mul_comm ..).trans hd⟩
    refine ⟨emit (root A ≫ f) z, stem_ext _ _ ?_ ?_, stem_ext _ _ ?_ ?_⟩

    · rw [← Category.assoc, pos, root_plug, node_emit]
    · change _ = emit _ _ (plug _ _ _)
      rw [plug_tip, emit_curl]
    · rw [← Category.assoc, rev, root_plug, node_emit, ← b.post_origin false f, h, b.post_origin]
    · change _ = emit _ _ (plug _ _ _)
      rw [plug_tip, emit_rev_tip]; rfl
  cover := by
    intro C y
    refine (b.lit y).mono ?_
    rintro D φ ⟨i,t,h⟩
    exact ⟨i, _, b.lamp_hit h⟩

def postFrame (i) : (ProjB.O1 M).Frame (b.rotor.post i) :=
  (b.post_lamp i).1.choose

lemma post_vec (i) : (b.postFrame i).vec = b.light (b.rotor.post i) i :=
  (b.post_lamp i).1.choose_spec

lemma post_charge : b.rotor.charge b.postFrame = curl A := by
  unfold Rotor.charge
  apply Frame.ratio_eq_of_scale
  apply Frame.ext
  rw [Frame.vec_scale, Frame.vec_map, Frame.vec_map, post_vec, post_vec, light_map, light_map]
  have h := (b.post_lamp false).map (pos A)
  rw [pos, plug_tip] at h
  exact h.2.symm

end Ports
end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
