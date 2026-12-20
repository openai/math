/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Radiate
public import OAI.NumberTheory.RankCircuits.VF.Forge.Scratch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot} {A B P : Band z}

/-- Scratch proof precision. -/
@[trop_unfold] abbrev trim := QS 39500000

@[trop_unfold] def taut (P : Band z) := trim.Mod ((pit z).price P)

@[trop_unfold] def whole (P : Band z) := (pit z).OK P ∧ trim.Mod ((pit z).ht P)

theorem whole.taut (p : whole P) : taut P := by xtrop only [p,(pit z).price_le p.1]

theorem whole.ray {j} (a : whole A) (b : whole B) (h : trim.Mod ((pit z).logSize j)) :
    whole (Forge.ray z A B j) :=
  ⟨a.1.add (((pit z).ok_natMat j).mul b.1),by unfold Forge.ray; xtrop⟩

theorem taut.stalk (p : taut P) : trim.Mod (z.main.price (stem z P)) := by
  xtrop only [p,price_stem P]

theorem taut.cheap (p : taut P) : z.main.Cheap (stem z P) := by xtrop only [p.stalk]

theorem taut.add (a : taut A) (b : taut B) : taut (A+B) := by xtrop
theorem taut.mul (a : taut A) (b : taut B) : taut (A*B) := by xtrop

abbrev hue (z : Archive) := (pit z).scalar

theorem hue_stem (z : Archive) (c) : stem z (hue z c) = z.main.scalar c :=
  (stem_clone z).scalar c

theorem log_rays {i} (h : i < rays) : trim.Mod ((pit z).logSize i) := by
  xtrop only [small_log z h]

theorem hue_nn {N} (m : trim.Mod ((pit z).logSize N)) :
    taut (hue z (z.k.nn N)) ∧ taut (hue z (-(z.k.nn N))) := by
  have t : taut ((pit z).natMat N) := by xtrop
  refine ⟨t,?_⟩
  rw [hue,Params.scalar_neg]
  unfold taut
  rw [Params.price_neg]
  exact t

theorem hue_inv {c} (p : whole (hue z c)) (n : c ≠ 0) : taut (hue z c⁻¹) := by
  have e := (pit z).price_scalar_inv (((pit z).ok_scalar_iff c).mp p.1) n
  rw [← Params.ht_scalar_eq] at e
  unfold hue at *
  xtrop

theorem hue_weights (z : Archive) {N i j}
    (m : trim.Mod ((pit z).logSize N)) (h : i < rays) (e : j < i) :
    let c := (z.k.nn N + -(z.k.nn j)) * (z.k.nn (i-j))⁻¹
    taut (hue z c) ∧ taut (hue z (1 + -c)) := by
  intro c
  have u : taut (hue z c) := by
    have v : trim.Mod ((pit z).logSize (i-j)) := log_rays
      (by standardize with h e; omega)
    rw [hue]
    unfold c
    rw [Params.scalar_mul,Params.scalar_add]
    exact ((hue_nn m).1.add (hue_nn (log_rays (e.trans h))).2).mul
      (hue_inv (show whole ((pit z).natMat (i-j)) from
        ⟨(pit z).ok_natMat _, by xtrop only [v]⟩) (by standardize with e; simp; omega))
  refine ⟨u,?_⟩
  unfold hue at *
  rw [Params.scalar_add,Params.scalar_neg,Params.scalar_one]
  xtrop only [u]

theorem combine (A B : Band z) (N : ℕˢ) {i j} (h : j < i) :
    let c := (z.k.nn N + -(z.k.nn j)) * (z.k.nn (i-j))⁻¹
    ray z A B N = ray z A B i * hue z c + hue z (1 + -c) * ray z A B j := by
  dsimp only [ray,hue,Params.natMat]
  erw [(pit z).matrix_mul_scalar,(pit z).scalar_mul_matrix,
    (pit z).scalar_mul_matrix,(pit z).scalar_mul_matrix,(pit z).scalar_mul_matrix]
  standardize with h
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have ne : ((i-j : ℕ) : _) ≠ (0 * A a b) := by rw [zero_mul]; exact_mod_cast (show i-j ≠ 0 by omega)
  rw [zero_mul] at ne
  rw [Nat.cast_sub h.le] at *
  field_simp
  ring

abbrev lance (z : Archive) (s) (A : Band z) := z.main.ver s (stem z A)

variable {U : (z.main.X s).Sub}

theorem lance_add (hs : z.main.Live s) (a : taut A) (b : taut B) :
    lance z s (A+B) = lance z s A + lance z s B := by
  unfold lance; rw [(stem_clone z).add,z.main.ver_add hs a.cheap b.cheap]

theorem lance_mul (hs : z.main.Live s) (a : taut A) (b : taut B) :
    lance z s (A*B) = (lance z s A).comp (lance z s B) := by
  unfold lance; rw [(stem_clone z).mul,z.main.ver_mul hs a.cheap b.cheap]

@[legal] theorem legal_lance : Legal (lance z) := by unfold lance stem; legal

/-- Symmetries guaranteed by quenching. -/
structure Chilled (U : (z.main.X s).Sub) : Prop where
  good : s.Good pin
  hueFixed (c) : taut (hue z c) → (lance z s (hue z c)).image U ⊆ₐ[trim] U
  spun (a : Spin z) : (lance z s a.P).image U ⊆ₐ[pin] U

namespace Chilled
variable (u : Chilled U)
include u

theorem live : z.main.Live s := by xtrop only [u.good]

theorem lance_line (a : whole A) (b : whole B) {N} (m : trim.Mod ((pit z).logSize N))
    {i j} (h : i < rays) (e : j < i) :
    (lance z s (ray z A B N)).image (Scratch.ker U (lance z s (ray z A B j)))
    ⊆ₐ[trim] (lance z s (ray z A B i)).image (Scratch.ker U (lance z s (ray z A B j))) ⊔ U := by
  obtain ⟨x,y⟩ := hue_weights z m h e
  have hi := (a.ray b (log_rays h)).taut
  have hj := (a.ray b (log_rays (e.trans h))).taut
  refine Scratch.interpolate _ _ _ _ _ _ ?_ ?_ (u.hueFixed _ x) (u.hueFixed _ y)
  · rw [combine A B N e,lance_add u.live (hi.mul x) (y.mul hj),
      lance_mul u.live hi x,lance_mul u.live y hj]
  · rw [← lance_mul u.live hj x,← lance_mul u.live x hj]
    exact congrArg (lance z s) ((pit z).scalar_comm ..).symm

end Chilled

end OAI.NumberTheory.RankCircuits.VF.Forge
