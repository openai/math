module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Anchor
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

variable {q : Primes}

lemma clean_det {g : GA} (e : dpos g = 1)
    (away : ∃ l, (evG l g).det = 1) (q) :
    (evG q g).det = 1 := by
  obtain ⟨l, hl⟩ := away
  have r : drat g = 1 := by
    have f : fieldUnit l (drat g) = 1 := by simpa [e, hl] using drat_mul_dpos g l
    have t := congrArg Units.val f
    rw [val_fieldUnit, Units.val_one] at t
    ext
    exact (Rat.cast_injective (α:=ℚ_[l])) (t.trans (by simp))
  simp [← drat_mul_dpos, e, r]

lemma fixedD (x : Gq q) (h : dpos (hereG q x) = 1) :
    x.det = 1 := by
  obtain ⟨l, hl⟩ := exists_ne q
  simpa using clean_det h ⟨l, by simp [hl]⟩ q

/-- Single-slot inertia link factors into an SL link and the diagonal tie. -/
lemma slot_bow {a : Link} {g : Gq q} {t : GLoc q}
    (hg : a.ga = hereG q g) (hb : a.base = loc q t) (ht : t ∈ inertia q) :
    ∃ x hx, a = slot q x hx * bow q t ht ∧ g = x * kin q (mirror q t) := by
  let c := a * (bow q t ht)⁻¹
  have cb : c.base = 1 := by simp [c, hb]
  let x := g * (kin q (mirror q t))⁻¹
  have cg : c.ga = hereG q x := by simp [c, hg, x]
  have hx := fixedD x (by rw [← cg, c.eqn, cb, map_one])
  exact ⟨x, hx, (mul_inv_eq_iff_eq_mul.mp (Duo.ext cg cb)), by simp [x]⟩
