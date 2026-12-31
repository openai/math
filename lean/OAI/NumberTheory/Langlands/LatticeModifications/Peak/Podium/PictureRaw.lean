module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumPicture
import OAI.NumberTheory.Langlands.Price.ProfileMap
import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.FareUtil

/-!
Apex of raw sequence in rigid category: its fare at each parameter is
determined by the raw realization via ranks.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open DG Lab _root_.CategoryTheory _root_.Filter Topology

section

variable {A B : TriCat.{0}} {P : Price A} {Q : Price B} {k : ℝ} {x : A} {y : B}

public lemma fare_eq_of_r (h : ∀ p, P.r p x = Q.r p y) :
    P.fare x = Q.fare y := by
  refine Fare.ext ?_ ?_ h
  · rw [Price.fare_m, Price.fare_m, ← (P.phaseLaw x).mass, ← (Q.phaseLaw y).mass,
      (P.phaseLaw x).unique (Q.phaseLaw y) h]
  · rw [Price.fare_Z, Price.fare_Z, ← (P.phaseLaw x).charge, ← (Q.phaseLaw y).charge,
      (P.phaseLaw x).unique (Q.phaseLaw y) h]

public lemma fare_scale (P : Price A) (hk : 0 < k) (x : A) :
    (P.scale k 0).fare x = k • P.fare x := by
  refine Fare.ext ?_ ?_ ?_
  · exact P.scale_mass hk _ _
  · rw [Price.fare_Z, Fare.smul_Z, Price.fare_Z, P.scale_Z hk, ray_zero,
      mul_one, Complex.real_smul]
  · intro p
    rw [Price.fare_r, Fare.smul_r, Price.fare_r, P.scale_r hk, sub_zero]

public lemma fare_smul_of_r (hk : 0 < k) (h : ∀ p, P.r p x = k * Q.r p y) :
    P.fare x = k • Q.fare y := by
  rw [← fare_scale Q hk]
  refine fare_eq_of_r fun p => ?_
  rw [Q.scale_r hk, sub_zero, h]

end

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]

/-- Being a strong sequence transfers just via object ranks. -/
public lemma strong_of_r {P : Price A.triCat} {Q : Price B.triCat}
    {F : Enh C A} {G : Enh C B} {k : ℝ} {X : Diag seq C}
    (hk : 0 < k) (h : ∀ p x, P.r p (F.ob x) = k * Q.r p (G.ob x))
    (t : Q.StrongSeq (G.comp X)) :
    P.StrongSeq (F.comp X) where
  cauchy p ε he := by
    filter_upwards [t.cauchy p (ε/k) (by positivity)] with i hi
    intro j ij
    have u := (lt_div_iff₀' hk).mp (hi ij)
    obtain ⟨z,g,r⟩ := C.triCat.cone (X.go ij)
    rw [G.comp_go, Q.rcost_eq p (G.exact r)] at u
    rw [F.comp_go, P.rcost_eq p (F.exact r)]
    exact (h p z).trans_lt u
  compact := by
    obtain ⟨a,b,t⟩ := t.compact
    refine ⟨a,b, fun p hp => ?_⟩
    have e := (t p hp).const_mul k
    rw [mul_zero] at e
    exact e.congr fun n => (h p (X.ob n)).symm

namespace Picture

variable {I : Type} {l : Filter I} {V : Podium} {P : Picture V C I} {K : Key} {vol : ℝ}
  {G : Enh C V.C} {f : Hear C} {X : Diag seq C} {inp : ℂ → Fare}

lemma Clear.at_price (h : P.Clear l K vol G f) (hv : 0 < vol) (real : Realizes f X inp)
    (z : ℂ) (hz : 0 < z.im) :
    (P.price z).StrongSeq (P.seed.comp X) ∧
    ∀ Y (u : P.seed.comp X ⟶ Y), seq.IsColim u →
      (P.price z).SRC u ∧ (P.price z).fare (Y.ob 0) = vol • inp z := by
  obtain ⟨A,i,-,fi,T,u,s,it⟩ := real z hz
  have e (p x) : (P.price z).r p (P.seed.ob x) = vol * A.price.r p (i.ob x) := by
    rw [← Price.fare_r, h.reads z hz, ← fi, Fare.smul_r, Price.fare_r]
  have a := strong_of_r hv e s.strong
  refine ⟨a, fun Y v t => ?_⟩
  have r := (a.src_iff (h.complete z hz).directComplete).mpr t
  rw [← it]
  refine ⟨r, fare_smul_of_r hv fun p => ?_⟩
  exact tendsto_nhds_unique (r.r p 0)
    (((s.r p 0).const_mul vol).congr fun n => (e p (X.ob n)).symm)

public lemma Clear.apex (h : P.Clear l K vol G f) (hv : 0 < vol) (real : Realizes f X inp) :
    ∃ Y, ∃ u : P.seed.comp X ⟶ Y, ∀ z : ℂ, 0 < z.im →
      (P.price z).SRC u ∧ (P.price z).fare (Y.ob 0) = vol • inp z := by
  have hi : 0 < Complex.I.im := by simp
  have dc := (h.complete _ hi).directComplete
  obtain ⟨Y,u,t⟩ := (h.at_price hv real _ hi).1.exists_src dc
  exact ⟨Y,u, fun z hz => (h.at_price hv real z hz).2 Y u (t.isColim dc)⟩

end Picture
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
