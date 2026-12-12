module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif

/-!
# Scaling morphisms

Given p = r⁴ p', q = r⁶ q', get a diagonal change of coordinates on the cubic.
We use this for diamond operators on the family.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic

open PSpace

variable {S T : Scheme.{0}} (C : Cubic S) (D : Cubic T) (φ : S ⟶ T)

section Algebra

variable {R : Type} [CommRing R]

def diag (a : R) (v : Fin 3 → R) : Fin 3 → R := ![a * v 0, v 1, a^3 * v 2]

lemma eqn_diag (a p q : R) (v : Fin 3 → R) :
    eqn p q (diag a v) = a ^ 3 * eqn (a^4*p) (a^6*q) v := by
  simp [eqn, diag]
  ring

lemma disc_diag (a p q : R) :
    (a^4*p)^3 - 27*(a^6*q)^2 = a^12 * (p^3 - 27*q^2) := by ring

end Algebra

lemma diag_generates {r : C.space.X.Raw} (hr : C.space.X.RegOn Set.univ r) (hu : IsUnit r) :
    C.coords.line.Generates (diag r C.z) := by
  have h := C.coords.generates
  constructor
  · intro i
    fin_cases i
    · exact (h.reg 0).left_mul (fun x => (hr x trivial).line)
    · exact h.reg 1
    · have : C.space.X.RegOn Set.univ (r^3) := (C.space.X.regOnSubring _).pow_mem hr _
      exact (h.reg 2).left_mul (fun x => (this x trivial).line)
  · intro x
    have u := Pi.isUnit_iff.mp hu x
    obtain ⟨i,hi⟩ := C.coords.exists_isUnit x
    refine ⟨i,?_⟩
    fin_cases i
    · exact u.mul hi
    · exact hi
    · exact (u.pow 3).mul hi

variable {r : S.Raw} (hp : C.p = r^4 * φ.rawMap D.p) (hq : C.q = r^6 * φ.rawMap D.q)
include hp hq

lemma isUnit_diag : IsUnit r := by
  have e : IsUnit (C.p ^ 3 - 27 * C.q ^ 2) := Pi.isUnit_iff.mpr (C.disc)
  rw [hp,hq,disc_diag,show r^12 = r * r^11 by ring] at e
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left e)

lemma exists_scale (hr : S.RegOn Set.univ r) :
    ∃ f : C.space.X ⟶ D.space.X, f ≫ D.space.π = C.space.π ≫ φ ∧
      ∀ (b : S.pt ℂ) (z : ℂ), f.pt (C.e b z) = D.e (φ.pt b) (b.eval r * z) := by
  have u := C.isUnit_diag D φ hp hq
  obtain ⟨f,fo,hf⟩ := D.exists_hom (C.space.π ≫ φ)
    (C.diag_generates (hr.map C.space.π) (u.map C.space.π.rawMap)) (by
      rw [eqn_diag, Scheme.Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply,
        ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hp, ← hq, C.eqn_z, mul_zero])
  refine ⟨f,fo,fun b z => D.pt_ext _ _ ?_ ?_⟩
  · rw [π_e, ← Scheme.pt.pt_comp, fo, Scheme.pt.pt_comp, π_e]
  have h := hf.rep (C.e b z)
  rw [Scheme.pt.pt_comp] at h
  have g {v} (hv : Rep (C.emb.pt (C.e b z)) v) :
      Rep (D.emb.pt (f.pt (C.e b z))) (diag (b.eval r) v) := by
    obtain ⟨t,rfl⟩ := ((C.coords.rep _).eq_iff hv).mp rfl
    convert h.unit_smul t using 1
    funext i
    fin_cases i <;> simp [diag, ← Scheme.pt.eval_pt] <;> exact mul_left_comm _ (t : ℂ) _
  have hn := (u.map b.eval).ne_zero
  have s : LatticeScale (C.pair b) (D.pair (φ.pt b)) (b.eval r) := by
    apply LatticeScale.of_coeffs hn
    · rw [pair₂,pair₂,hp,map_mul,map_pow,Scheme.pt.eval_pt,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
    · rw [pair₃,pair₃,hq,map_mul,map_pow,Scheme.pt.eval_pt,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  by_cases hz : z ∈ (C.pair b).lattice
  · have hb := g (v := ![0,1,0]) (by rw [C.e_inf hz]; exact C.rep_inf b)
    rw [D.e_inf ((s.mem z).mpr hz)]
    exact (hb.eq_iff (D.rep_inf _)).mpr ⟨1,by simp [diag]⟩
  · symm
    refine ((D.rep_e ((s.mem z).not.mpr hz)).eq_iff (g (C.rep_e hz))).mpr
      ⟨(pow_ne_zero 3 hn).isUnit.unit,?_⟩
    funext i
    change b.eval r ^ 3 * _ = _
    rw [s.X,s.Y]
    fin_cases i <;> simp [diag] <;> field_simp

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
