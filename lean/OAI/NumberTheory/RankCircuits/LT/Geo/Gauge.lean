module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Lattice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

def Leveled (f : C_c(G, ℂ)) := Ade.level K (fun a => ∀ x, f (x*a) = f x)

theorem Leveled.shift {f : C_c(G, ℂ)} (h : Leveled f) (a m) : Leveled (shift a m f) :=
  Ade.level_mono h fun _ e x => by rw [shift_apply,← mul_assoc,e,shift_apply]

theorem leveled {A : Amp G} {f : C_c(G, ℂ)} (h : A.Has f) (l : Ade.rightLevel K A) :
    Leveled f := by
  refine Ade.level_mono l fun a e x => ?_
  have d := h.mul_point a
  rw [e] at d
  simpa using congrFun (h.unique d) (x*a)

namespace Side

variable (s : Side t K) (S : Finset Row) (a : ℝ) (m : Step)

def gauge (f : C_c(G, ℂ)) (p : Param E S → ℂ) : ℂ :=
  ∫ x, shift a m f x * p (s.castH S (head K S x)) ∂Measure.haar

private theorem gauge_eq {A : Amp G} {f : C_c(G, ℂ)} (hf : A.Has f)
    {p : Param E S → ℂ} (hp : Continuous p) :
    s.gauge S a m f p = A (fun x =>
      p (readout S (expand (knob E (s.n*a) m⁻¹) (s.cast x)))) := by
  rw [hf.eval (by fun_prop),gauge]
  rw [← integral_mul_left_eq_self _ (boom K a m⁻¹)]
  simp_rw [head_cast,cast_boom,shift_apply,map_inv,mul_inv_cancel_left]

theorem gauge_same {A B}
    (matchup : t.Matches A B)
    {f : C_c(GL2 (Ade E), ℂ)} {g : C_c(GL2 (Ade F), ℂ)}
    (hf : A.Has f) (hg : B.Has g) {p : Param E S → ℂ} (hp : Continuous p) :
    (up t).gauge S a m f p = (down t).gauge S (t.d*a) m g p := by
  rw [gauge_eq _ _ _ _ hf hp,gauge_eq _ _ _ _ hg hp,cast_up,cast_down]
  rw [show (down t).n = 1 from rfl,Nat.cast_one,one_mul]
  exact matchup.eval (f := fun y => p (readout S (expand (knob E (t.d*a) m⁻¹) y))) (by fun_prop)

theorem gauge_missing {q : Token t} {r : Row}
    (no : ¬∃ δ, s.SolvesB q r δ) (hr : r ∈ S) (f : C_c(G, ℂ)) :
    ∃ U ∈ 𝓝 (radial q S 1), ∀ p, Function.support p ⊆ U → s.gauge S a m f p = 0 := by
  let u x := s.castH S (head K S x)
  have c : Continuous u := by simp only [u,head_cast]; fun_prop
  let D := u '' tsupport (shift a m f)
  refine ⟨Dᶜ,((shift a m f).hasCompactSupport.image c).isClosed.isOpen_compl.mem_nhds ?_,?_⟩
  · rintro ⟨x,-,e⟩
    exact no (s.solvesB_of_cast q r (x := Ade.getG r x) (congrFun e ⟨r,hr⟩))
  · intro p hp
    have e (x) : shift a m f x * p (u x) = 0 := by
      rw [mul_eq_zero]
      refine or_iff_not_imp_left.mpr fun hx => ?_
      by_contra h
      exact hp h ⟨x,subset_tsupport _ hx,rfl⟩
    unfold gauge
    unfold u at e
    simp_rw [e]
    exact integral_zero ..

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
