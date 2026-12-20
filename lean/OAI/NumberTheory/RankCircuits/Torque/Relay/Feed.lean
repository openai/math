/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Quota

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Pas

variable {S A : NSA.Obj.{0}}

abbrev Bit (S : NSA.Obj.{0}) : Type := HP S (fixed Bool)

namespace Bit

variable (p : Bit S)

@[internal] def leg (i j : Bool) : zMat S := ★(cross p i j)

@[internal] def take (i : Bool) (f : S ⟶ᵢ A) : S ⟶ᵢ A := ★(fun s => f (p.put s i))

lemma take_free (i) (f : S ⟶ᵢ A) : hpFree p (p.take i f) := by
  standardize
  intro s j
  simp

@[internal] def tint (i : Bool) : Swatch S := ★(fun s => p.get s == i)

variable [HIdx S]

lemma leg_diag (i) : p.leg i i = zMask (p.tint i) := by
  standardize
  rw [cross_diag]
  simp

lemma ht_leg (i j) : zHt (p.leg i j) = 0 := by
  have h : HFinite S := inferInstance
  standardize with h
  let := Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  apply (zHeight_infM ..).trans
  rw [zHeight_le]
  cases i <;> cases j <;> simp [Matrix.single]

lemma load_leg (i j) : LoadsMat (p.leg i j) := by
  unfold LoadsMat
  rw [p.ht_leg]
  trop

omit [HIdx S] in
lemma fits_send (i j) (f : S ⟶ᵢ A) : Fits (p.leg i j) f (p.take j f) := by
  standardize
  intro s t h
  obtain ⟨e, _, hj, _⟩ := cross_ne p h
  rw [← hj]
  show f t = f (p.put s (p.get t))
  rw [e]

omit [HIdx S] in
lemma fits_recv (i j) (f : S ⟶ᵢ A) : Fits (p.leg i j) (p.take i f) f := by
  standardize
  intro s t h
  obtain ⟨e, hi, _, _⟩ := cross_ne p h
  rw [← hi]
  show f (p.put t (p.get s)) = f s
  rw [e.symm]

end Bit

namespace Board

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (b : Board S V) (p : Bit S)

def leg (i j : Bool) : V.End := b.seat (p.leg i j)

def remix : (V ×ₕ V).End :=
  ((b.leg p false false).copair (b.leg p true false)).pair
  ((b.leg p false true).copair (b.leg p true true))

lemma remix_apply {o} (v : (V ×ₕ V).El o) :
    b.remix p v =
      (b.leg p false false v.fst + b.leg p true false v.snd).pair
      (b.leg p false true v.fst + b.leg p true true v.snd) := by simp [remix]

variable [HIdx S]

lemma leg_diag (i) : b.leg p i i = b.mask (p.tint i) := by
  unfold leg mask
  rw [p.leg_diag]

namespace Covers

variable {b} {ok} (h : b.Covers ok)
include h

lemma ok_leg (i j) : ok (p.leg i j) :=
  h.cheap (by rw [p.ht_leg]; trop)

lemma leg_mul (i j k l) :
    b.leg p i j * b.leg p k l = if j = k then b.leg p i l else 0 := by
  unfold leg
  rw [← h.mul (h.ok_leg ..) (h.ok_leg ..)]
  split
  · subst k
    congr 1
    standardize
    simp [cross_mul]
  · rename_i g
    rw [← h.zero]
    congr 1
    standardize
    simp [cross_mul,g]

lemma leg_sum :
    b.leg p false false + b.leg p true true = 1 := by
  unfold leg
  rw [← h.add (h.ok_leg ..) (h.ok_leg ..), ← h.one]
  congr 1
  standardize
  exact cross_sum _

lemma remix_twice {o} (v : (V ×ₕ V).El o) :
    b.remix p (b.remix p v) = v := by
  simp [remix_apply, ← Hom.mul_apply, h.leg_mul,
    ← Hom.add_apply, h.leg_sum]

def relay : (V ×ₕ V).Aut :=
  ⟨b.remix p, Hom.bijective_of_inverse _ (h.remix_twice p) (h.remix_twice p)⟩

lemma relay_hom : (h.relay p).hom = b.remix p := rfl

lemma relay_inv : (h.relay p)⁻¹ = h.relay p := by
  rw [inv_eq_iff_mul_eq_one]
  apply Iso.hom_injective
  rw [Iso.hom_mul, Iso.hom_one, h.relay_hom]
  apply Hom.ext
  intro v; rw [Hom.mul_apply,h.remix_twice,Hom.one_apply]

lemma return_relay (F : (V ×ₕ V).Flag) : h.relay p • (h.relay p • F) = F := by
  nth_rw 1 [← h.relay_inv p]
  exact inv_smul_smul ..

end Covers

end Board

end Pas
