module
public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-! Frobenius matching the inverse of the usual diagonal. -/

lemma inertia_cyclHat {q : Primes} {t} (ht : t ∈ inertia q) :
    cyclHat (loc q t) = Pi.mulSingle q (cycl q (loc q t)) := by
  funext r
  rw [cyclHat_apply]
  rcases eq_or_ne r q with rfl|ne
  · simp
  · simp [ne, cycl_unram ne ht]

variable (q : Primes)

lemma exists_glide : ∃ t : GLoc q,
    t * (frob q)⁻¹ ∈ inertia q ∧ cyclHat (loc q t) = primeHat q := by
  obtain ⟨t, ht, e⟩ := cycl_onto_inertia q (cycl q (loc q (frob q)))⁻¹
  refine ⟨t * frob q, by simpa using ht, ?_⟩
  funext r
  rw [cyclHat_apply, map_mul, map_mul]
  rcases eq_or_ne r q with rfl|ne
  · rw [e, inv_mul_cancel, primeHat_self]
  · rw [cycl_unram ne ht, one_mul]
    exact Units.ext ((cycl_frob ne).trans (primeHat_ne ne).symm)

def glide : GLoc q := (exists_glide q).choose

lemma glide_adjust :
    glide q * (frob q)⁻¹ ∈ inertia q := (exists_glide q).choose_spec.1

lemma glide_cyclHat :
    cyclHat (loc q (glide q)) = primeHat q := (exists_glide q).choose_spec.2

lemma glide_froben : Froben q (glide q) := by
  have e := (air_eq_one q).mpr (glide_adjust q)
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [← air_eq_drift, e, air_eq_drift]
  exact froben_frob q

lemma glide_cycl : cycl q (loc q (glide q)) = 1 := by
  rw [← cyclHat_apply, glide_cyclHat, primeHat_self]

lemma glide_dpos :
    dpos ((hereG q (GL2.diagA (uniformizer q)))⁻¹) = cyclHat (loc q (glide q)) := by
  simp [glide_cyclHat]

lemma inertia_dpos {t} (ht : t ∈ inertia q) (k : Kq q)
    (e : k.det = cycl q (loc q t)) :
    dpos (hereK q k) = cyclHat (loc q t) := by
  rw [inertia_cyclHat ht, dpos_hereK, e]

lemma dpos_one {g : GA} (det : ∀ r, (evG r g).det = 1) : dpos g = 1 := by
  simpa using (drat_dpos_congr (g:=g) (h:=1) (by simp [det])).2

lemma dpos_local {x : Gq q} (hx : x.det = 1) : dpos (hereG q x) = 1 := by
  refine dpos_one (fun r => ?_)
  rcases eq_or_ne r q with rfl|ne <;> simp [*]
