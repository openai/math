/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Duet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp

variable {E : EC.Env}

@[internal] def solo (s : Rod E) (q : ℝˢ) : Pool E (fixed Unit) :=
  Pool.mk (iconst _ s) (iconst _ q)

@[simp] theorem solo_root (s : Rod E) (q i) : (solo s q).root i = s := by standardize; rfl
@[simp] theorem solo_rate (s : Rod E) (q i) : (solo s q).rate i = q := by standardize; rfl

@[internal] def soloVec (n : ℕˢ) : Slant (fixed Unit) :=
  ★(fun _ _ => (n : ℤ))

theorem soloVec_cast (n b i) : (soloVec n b i : ℝˢ) = n := by standardize; simp

theorem solo_rod (s : Rod E) (q n) :
    (solo s q).rod (soloVec n) = n • s := by
  standardize
  funext x
  simp [Spectral.Pool.rod,finsum_eq_sum_of_fintype]

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

variable {g : Scale} {s : Rod z.E} {q q' : ℝˢ}
  {X : z.Z.Pt} {Z : Pin → z.Z.Pt} {L : Loss z.Z}

variable {z}

theorem Venue.solo [z.PitchEngine] (v : z.Venue g Z) (f : Fine z.E g q)
    (e : Loss.Exposed g z.sounds (z.duet s q) L) (w) :
    z.Resonates g (solo s q) (L.prox w Z) := by
  apply v.resonates
  · exact ⟨by trop, inferInstance, fun i => by rw [solo_rate]; exact f⟩
  rw [poolLoad_eq]
  simp only [solo_rate,solo_root]
  rw [show Loss.rsum (fun _ : fixed Unit => z.duet s q) = z.duet s q by
    ext; rw [Loss.rsum_apply (by legal),
      Scale.sum_const (I:=fixed Unit),show (hcard (fixed Unit) : ℝˢ) = 1 by standardize; simp]
    simp only [Scale.res_one,one_mul]]
  exact e.scale_left (by rtrop)

namespace Resonates

theorem soloFine (r : z.Resonates g (solo s q) X) : Fine z.E g q := by
  simpa only [solo_rate] using r.ready.fine (std ())

theorem soloCostN (r : z.Resonates g (solo s q) X) (n : ℕˢ) (f : Fine z.E g q')
    (m : g.Mod ((n:ℝˢ)^2 * q / q')) :
    r.Costs (z.duet (n • s) q' X) (fun _ _ _ => (n:ℝˢ)^2 * q / q') := by
  rw [← solo_rod s q n]
  have := r.soloFine
  refine (r.costs_duet (soloVec n) f (fun b i => by
    rw [Pool.factor,solo_rate,soloVec_cast]; trop)).atMatrix ?_
  intro b i j
  simp only [Pool.factor,solo_rate,soloVec_cast]
  rw [← pow_two,mul_pow,div_pow,
    show hsqrt q ^2 = q by trop,show hsqrt q' ^2 = q' by trop]
  ring_nf; trop

theorem soloCost (r : z.Resonates g (solo s q) X) :
    r.Costs (z.duet s q X) (fun _ _ _ => 1) := by
  have p : (↑(1:ℕˢ):ℝˢ)^2 * q / q = 1 := by
    rw [show (↑(1:ℕˢ):ℝˢ) = 1 by standardize; simp,
      one_pow,one_mul,div_self (by trop [r.soloFine])]
  simpa only [p,show (1:ℕˢ) • s = s by standardize; simp]
    using r.soloCostN 1 r.soloFine (by rw [p]; trop)

theorem repriseSolo [z.PitchEngine] (r : z.Resonates g (solo s q) X) (n : ℕˢ) (f : Fine z.E g q')
    (m : g.Mod ((n:ℝˢ)^2 * q / q')) :
    z.duet (n • s) q' X =ₐ[g.v] ((n:ℝˢ)^2 * q / q') * (z.duet s q X).val :=
  (r.soloCostN n f m).eq (r.soloCost.scale _ m)
    (fun _ _ _ => by rw [mul_one]; trop)

end Resonates

end Archive
end OAI.NumberTheory.RankCircuits
