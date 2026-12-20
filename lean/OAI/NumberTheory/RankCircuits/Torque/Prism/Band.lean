module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Matrix
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Matrix Pas

namespace Rail

variable {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ} (R : Rail S m)

def conjugate {A : Type*} [Ring A] (k : ℕ) (f : S → A) : Matrix S S A :=
  icast A (R.decode k) * diagonal f * icast A R.encode

section

variable {A : Type*} [Ring A]

lemma conjugate_eq (k : ℕ) (f : S → A) :
    R.conjugate k f =
      R.strip.vary (fun s =>
        icast A (decCell m k (R.gap s)) *
        diagonal (fun i => f (R.strip.put s i)) *
        icast A (binCell m (R.gap s))) := by
  unfold conjugate icast encode decode
  rw [R.strip.vary_mul, R.strip.vary_mul, R.strip.vary_diagonal,
    R.strip.vary_map, R.strip.vary_map]
  · simp
  · simp
  · simp
  · intro s i
    simp
  · intro s i
    simp


lemma conjugate_fiber (k : ℕ) (f : S → A) {s t} (h : R.strip.Fiber s t) :
    R.conjugate k f s t =
      (icast A (decoder m k (R.gap s)) *
       diagonal (fun i => f (R.strip.put s i)) *
       icast A (binM (2*m) (twinZ (m := m) (R.gap s)))) (R.index s) (R.index t) := by
  rw [conjugate_eq, R.strip.vary_of_fiber _ h]
  rfl

lemma conjugate_mahler {k} (hk : R.Fits k) {f : S → A} {s t} {g : ℤ → A} {d}
    (hg : IsMahler d g)
    (h : ∀ i, f (R.strip.put s i) = g (R.node (R.strip.put s i)))
    (wide : (R.index t).val + d ≤ (R.index s).val) :
    R.conjugate k f s t = 0 := by
  by_cases p : R.strip.Fiber s t
  · simp_rw [conjugate_fiber _ _ _ p, h, node_put]
    exact conjugate_band (decoder_spec (hk s)).2 hg _ _ wide
  · rw [conjugate_eq, R.strip.vary_of_not _ p]

end

lemma conjugate_ideal {A : Type*} [CommRing A] {k} (hk : R.Fits k)
    {power} (hp : R.Affine power) (I : Ideal A) (u : Aˣ) (hu : (u-1 : A) ∈ I)
    (s t : S) :
    R.conjugate k (fun v => (↑(u ^ power v) : A)) s t ∈
      I ^ ((R.index s).val - (R.index t).val) := by
  by_cases p : R.strip.Fiber s t
  · obtain ⟨a,b,h⟩ := hp s
    simp_rw [conjugate_fiber _ _ _ p, h, node_put]
    exact conjugate_unit_mem (decoder_spec (hk s)).2 I u hu a b _ _
  · rw [conjugate_eq, R.strip.vary_of_not _ p]
    exact Ideal.zero_mem _

/-- Shutter blackout input: a periodic function of an affine power,
allowing also a choice of function per cell. -/
lemma conjugate_periodic {A : Type*} [Ring A] {k} (hk : R.Fits k)
    {power} (hp : R.Affine power) {p e : ℕ} (pp : p.Prime) (kill : (p : A)^e = 0)
    {f : S → A} {s t}
    {g : ℤ → A} (per : ∀ z, g (z+p) = g z)
    (h : ∀ i, f (R.strip.put s i) = g (power (R.strip.put s i)))
    (wide : (R.index t).val + p*e ≤ (R.index s).val) :
    R.conjugate k f s t = 0 := by
  obtain ⟨a,b,ha⟩ := hp s
  have mah : IsMahler (p*e) g := isMahler_periodic pp per (by
    funext z
    simp [nsmul_eq_mul, kill])
  exact R.conjugate_mahler hk (mah.affine a b) (fun i => by rw [h, ha]) wide

end Rail
end OAI.NumberTheory.RankCircuits.Prism
