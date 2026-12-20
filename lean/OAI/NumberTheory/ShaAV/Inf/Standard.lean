module

public import OAI.NumberTheory.ShaAV.Inf.Tracks
public import OAI.NumberTheory.ShaAV.Inf.Group
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.AV.Group

/-!
# Infinitesimal multiplication and addition factors

The factors are defined by evaluating the presenting forms in a chart around
the output of a regular map. The projective presentation calculus lifts
all identities between these factors to infinitesimal points.

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p q : X.Inf R)

/-- Scalar factor for multiplication-by-n. -/
def normer (n : ℤ) : R :=
  p.factor X (fun x => n • x) (n.natAbs ^ 2) (X.normer n)

/-- Scalar factor for simultaneous addition and subtraction. -/
def para : R :=
  (p.pair q).factor (X.prod X) (fun z => (z.1+z.2, z.1-z.2)) 2 (fun z => X.para z.1 z.2)

@[simp] lemma res_normer (n : ℤ) : Aug.res (p.normer n) = X.normer n p.base := by
  rw [normer, res_factor]

@[simp] lemma res_para : Aug.res (p.para q) = X.para p.base q.base := by
  rw [para, res_factor, pair_base]

@[simp] lemma map_normer (f : R →ₐ[ℂ] S) (n : ℤ) :
    (p.map f).normer n = f (p.normer n) := by simp [normer, factor]

@[simp] lemma map_para (f : R →ₐ[ℂ] S) :
    (p.map f).para (q.map f) = f (p.para q) := by
  unfold para factor
  rw [← pair_map, map_base, map_form]

@[simp] lemma lift_factor {A B : PV} (x : A) (φ : A → B) (d : ℕ) (f : A → ℂ) :
    (A.lift x : A.Inf R).factor B φ d f = algebraMap ℂ R (f x) := by
  simp [factor, var]

@[simp] lemma lift_normer (x : X) (n : ℤ) :
    (X.lift x : X.Inf R).normer n = algebraMap ℂ R (X.normer n x) := by
  simp [normer]

@[simp] lemma lift_para (x y : X) :
    (X.lift x : X.Inf R).para (X.lift y) = algebraMap ℂ R (X.para x y) := by
  simp [para]

lemma sub_eq : p - q = (p.pair q).push X.reg_sub := by
  have h := (p.pair q).push_add (X.reg_fst X) ((X.reg_snd X).neg)
  rw [show (p.pair q).push ((X.reg_snd X).neg) = - (p.pair q).snd
    from (p.pair q).push_neg _, ← fst, pair_fst, pair_snd] at h
  rw [sub_eq_add_neg, ← h]
  exact (p.pair q).push_congr (funext fun z => (sub_eq_add_neg _ _).symm)

variable [X.Standard]

@[simp] lemma unit_normer (n : ℤ) : IsUnit (p.normer n) := by simp [Aug.isUnit_iff]
@[simp] lemma unit_para : IsUnit (p.para q) := by simp [Aug.isUnit_iff]

lemma tracks_normer (n : ℤ) :
    Tracks p (n • p) (p.normer n) (fun x => n • x) (n.natAbs ^ 2) (X.normer n) := by
  refine ⟨X.reg_zsmul n, X.normer_mem n, ?_, rfl⟩
  exact (p.push_zsmul (.id _) n (X.reg_zsmul n)).trans (by rw [push_id])

lemma tracks_para :
    Tracks (p.pair q) ((p+q).pair (p-q)) (p.para q)
      (fun z => (z.1+z.2, z.1-z.2)) 2 (fun z => X.para z.1 z.2) := by
  refine ⟨X.reg_add.pair X.reg_sub, ?_, ?_, rfl⟩
  · intro ij
    change (fun z : X.prod X => X.para z.1 z.2 *
      (X.coord (z.1+z.2) (ofLex ij).1 * X.coord (z.1-z.2) (ofLex ij).2)) ∈ _
    simpa only [mul_assoc] using X.para_mem (ofLex ij).1 (ofLex ij).2
  · rw [add_eq p q, sub_eq p q]
    exact push_pair _ X.reg_add X.reg_sub

lemma form_normer (n : ℤ) (i : X.ι) :
    p.form (n.natAbs ^ 2) (fun x => X.normer n x * X.coord (n • x) i) =
      p.normer n * (n • p).coord i :=
  (p.tracks_normer n).form i

lemma form_normer_pow (n : ℤ) {m : ℕ} {f : X → ℂ} (hf : f ∈ X.forms m) :
    p.form (n.natAbs ^ 2 * m) (fun x => X.normer n x ^ m * f (n • x)) =
      p.normer n ^ m * (n • p).form m f :=
  (p.tracks_normer n).pull hf

lemma form_para (i j : X.ι) :
    (p.pair q).form 2
        (fun z => X.para z.1 z.2 * X.coord (z.1+z.2) i * X.coord (z.1-z.2) j) =
      p.para q * (p+q).coord i * (p-q).coord j := by
  simp only [mul_assoc]
  exact (p.tracks_para q).form (toLex (α := X.ι × X.ι) (i,j))

lemma form_para_pow {m : ℕ} {f g : X → ℂ} (hf : f ∈ X.forms m) (hg : g ∈ X.forms m) :
    (p.pair q).form (2*m)
        (fun z => X.para z.1 z.2 ^ m * f (z.1+z.2) * g (z.1-z.2)) =
      p.para q ^ m * (p+q).form m f * (p-q).form m g := by
  simp only [mul_assoc]
  rw [← form_prod _ _ hf hg]
  exact (p.tracks_para q).pull (X.prod_mem X hf hg)

lemma mulPoly_eval (n : ℤ) (i : X.ι) :
    MvPolynomial.aeval p.coord (X.mulPoly n i) = p.normer n * (n • p).coord i := by
  rw [← p.form_ev (X.mulPoly_homogeneous n i), ← form_normer]
  congr 1
  funext x
  rw [X.ev_apply, X.mulPoly_eval]

lemma dup_eval (i : X.ι) :
    MvPolynomial.aeval p.coord (X.dup i) = p.normer 2 * ((2 : ℕ) • p).coord i := by
  simpa only [AV.dup, two_smul] using p.mulPoly_eval 2 i

lemma addPoly_eval (i j : X.ι) :
    MvPolynomial.aeval (p.pair q).coord (X.addPoly i j) =
      p.para q * (p+q).coord i * (p-q).coord j := by
  rw [← (p.pair q).form_ev (X.addPoly_homogeneous i j), ← form_para]
  congr 1
  funext z
  rw [ev_apply]
  exact X.addPoly_eval z.1 z.2 _ _

@[simp] lemma normer_zero (n : ℤ) : (0 : X.Inf R).normer n = 1 := by
  rw [← lift_zero, lift_normer, X.normer_zero, map_one]

lemma normer_mul (m n : ℤ) :
    p.normer (m * n) = (n • p).normer m * p.normer n ^ (m.natAbs ^ 2) := by
  rw [mul_comm ((n • p).normer m)]
  exact (p.tracks_normer _).eq (((n • p).tracks_normer m).comp (p.tracks_normer n))
    (fun x => mul_smul _ _ _)
    (by rw [Int.natAbs_mul, mul_pow, mul_comm])
    (fun x => (X.normer_mul m n x).trans (mul_comm _ _))

@[simp] lemma para_zero_right : p.para 0 = 1 := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((p.tracks_para 0).comp (i.pair c)).eq (i.pair i)
    (fun x => by simp) rfl (fun x => by simp)
  simpa using e

lemma para_zero_left : (0 : X.Inf R).para p = p.normer (-1) := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((tracks_para 0 p).comp (c.pair i)).eq (i.pair (p.tracks_normer (-1)))
    (fun x => by simp) rfl (fun x => by simp [X.para_zero_left])
  simpa using e

lemma para_self : p.para p = p.normer 2 := by
  have i := Tracks.id p
  have c := Tracks.const p (0 : X)
  have e := ((p.tracks_para p).comp (i.pair i)).eq ((p.tracks_normer 2).pair c)
    (fun x => by simp [two_smul]) rfl (fun x => by simp [X.para_self])
  simpa using e

lemma para_zsmul (n : ℤ) :
    (n • p).para (n • q) * p.normer n ^ 2 * q.normer n ^ 2 =
      p.para q ^ (n.natAbs ^ 2) * (p+q).normer n * (p-q).normer n := by
  have h (p q : X.Inf R) := (p.tracks_normer n).prod (q.tracks_normer n)
  rw [mul_assoc, ← mul_pow, mul_comm, mul_assoc _ ((p+q).normer n)]
  refine (((n • p).tracks_para (n • q)).comp (h p q)).eq
    ((h _ _).comp (p.tracks_para q))
    (fun z => by simp [smul_add, smul_sub]) (mul_comm _ _) (fun z => ?_)
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  rw [mul_pow, mul_comm, ← mul_assoc, X.para_zsmul, mul_assoc]

end SAV.PV.Inf
