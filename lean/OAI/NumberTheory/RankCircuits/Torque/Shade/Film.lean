module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Foil
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


namespace Prism.Rail

open Matrix

variable {S I K : Type} [Field K]
variable {m : ℕ}

def Periodic (R : Rail S m) (k r : S → ℤ) (p : Nat.Primes) :=
  ∀ s, ∃ g : ℤ → ℤ, (∀ i, g (i + p.val) = g i) ∧
    ∀ i, r (R.strip.put s i) = g (k (R.strip.put s i))

private abbrev mask [DecidableEq S] (c : S → Bool) : Matrix S S ℤ :=
  diagonal fun s => if c s then 1 else 0

private abbrev lay (I K : Type) [Field K] (P : Matrix S S ℤ) :=
  strand I (icast K P)

variable [DecidableEq S] [DecidableEq I]

private lemma lay_mask (c : S → Bool) :
    lay I K (mask c) =
      diagonal (fun i => if c i.1 then 1 else 0) := by
  rw [← strand_diag (fun i => if c i then (1:K) else 0)]
  refine congrArg (strand I) ?_
  ext i j
  simp [icast_apply,mask,diagonal_apply]

variable [Fintype S] [Fintype I]
variable {p : Nat.Primes} {w : FinEmb K p}


private lemma sandwich (R : Rail S m) (h e : ℕ) (A : S → Matrix I I K)
    (ok : TinMat w (bundle A)) (s t : S × I) :
    Pas.clip w e ((lay I K (R.decode h) * bundle A * lay I K R.encode) s t) =
      R.conjugate h (fun u => Pas.clip w e (A u s.2 t.2)) s.1 t.1 := by
  have cool (u) : A u s.2 t.2 ∈ tin w := by
    simpa [bundle_apply] using ok (u,s.2) (u,t.2)
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [lay,strand_mul_bundle,strand_apply, mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, icast_apply]
  rw [clip_sum,conjugate,Matrix.mul_apply]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.mul_diagonal,icast_apply,icast_apply,
      Pas.clip_mul e (mul_mem (intCast_mem ..) (cool u)) (intCast_mem ..),
      Pas.clip_mul e (intCast_mem ..) (cool u),clip_intCast,clip_intCast]
  · exact fun u => mul_mem (mul_mem (intCast_mem ..) (cool u)) (intCast_mem ..)

private lemma blackout [f : Fintype (S × I)] (R : Rail S m) {h} (hf : R.Fits h)
    {k r} (aff : R.Affine k) (per : R.Periodic k r p)
    (A : S → Matrix I I K) (ok : TinMat w (bundle A))
    (link : ∀ s t, r s = r t → A s = A t)
    (e : ℕ) {c d : S → Bool}
    (low : ∀ i j, c i = true → d j = true →
      (R.index j).val + p.val*e ≤ (R.index i).val) :
    clipMat w e
      (lay I K (mask c) *
        (lay I K (R.decode h) * bundle A * lay I K R.encode * lay I K (mask d))) =
      clipMat w e 0 := by
  obtain rfl : f = instFintypeProd _ _ := Subsingleton.elim ..
  ext s t
  rw [lay_mask,lay_mask,clipMat_apply,diagonal_mul,mul_diagonal,clipMat_zero,Matrix.zero_apply]
  split
  · split
    · rename_i a b
      rw [mul_one, one_mul, sandwich _ _ _ _ ok]
      have fac : Function.FactorsThrough A r := fun {_ _} => link _ _
      obtain ⟨g,recur,eq⟩ := per s.1
      let B := Function.extend r A 0
      refine R.conjugate_periodic hf aff p.prop (tint_pow w e)
        (g := fun z => Pas.clip w e ((B (g z)) s.2 t.2))
        (fun z => by rw [recur]) ?_ (low _ _ a b)
      intro i
      rw [← eq]
      simp [B,fac.extend_apply]
    · simp [clip_zero]
  · simp [clip_zero]

end Prism.Rail

namespace Prism.Rotor

@[internal] def Periodic {S : NSA.Obj.{0}} {m} (D : Rotor S m) (p : HPrime)
    (r : Shift S) : Prop :=
  ★(D.rail.Periodic D.k r p)

variable {z : Archive} {p : HPrime} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ} {r : Shift z.Spect}

lemma blackout_local (v : D.Valid t) (w : D.Sized) (per : D.Periodic p r)
    (T : Torch z) (ok : z.main.OkLocal (z.main.atPrime p (T.branch (T.rock r))))
    (e : ℕˢ) {c d : Swatch z.Spect}
    (low : ∀ i j, c i = std true → d j = std true →
      hval (D.index j) + p.nat*e ≤ hval (D.index i)) :
    z.main.MatchTint e
      (z.hitch p (zMask c) *
        ((z.hitch p D.decode * z.main.atPrime p (T.branch (T.rock r)) * z.hitch p D.encode) *
          z.hitch p (zMask d)))
      0 := by
  have s : HFinite z.Spect := inferInstance
  have i : HFinite (Rest z) := inferInstance
  have fits := v.fits w
  have aff := v.affine
  standardize with s i fits aff per ok low
  let := @Fintype.ofFinite _ s
  let := @Fintype.ofFinite _ i
  classical
  intro place σ
  apply Rail.blackout (f := Fintype.ofFinite _) _ fits aff per
  · exact ok place σ
  · intro x y h
    simp [h]
  · exact low
