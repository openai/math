module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerPlan
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Three chaining regimes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Breaker

variable {m n : ℕ} {s : Spin}

private lemma lag (hm : (2:ℝ)^2048 ≤ m) (h : m ≤ n) :
    2^musicBits m * (n:ℝ)^608 ≤ 2^n := by
  have m0 : 10^16 ≤ m := by growth [hm]
  let g := n - musicBits m
  have hg : n ≤ g * 10^17 := by unfold g musicBits; omega
  have e : (2:ℝ)^musicBits m * 2^g = 2^n := by
    rw [←pow_add,Nat.add_sub_of_le ((musicBits_le m).trans h)]
  rw [← e]
  gcongr
  growth [hm,h,hg]

private lemma rising (hm : (2:ℝ)^2048 ≤ m) (h : m ≤ n) :
    let A := 2^n / (n:ℝ)^8
    Specs n A 1 m 1 ((n:ℝ)^2) (A/2^n) (1/(n:ℝ)^2) := by
  dsimp only
  constructor <;> growth [hm,h,lag hm h]

private lemma short (hm : (2:ℝ)^2048 ≤ m) :
    ∃ l : Lens, l.gap ≤ 0.0005 ∧ (l.n:ℝ) = (2^m)^1008 ∧
      Specs (2^m) l.f 1 m (2^m) ((2^m)^2) (2*l.h) 0.0001 := by
  let l : Lens :=
    ⟨(2^m)^1008, 1/(2^m)^8, 0.0005, by growth [hm], by positivity, by norm_num⟩
  have n : (l.n:ℝ) = (2^m)^1008 := by dsimp [l]; push_cast; rfl
  have h : l.h = 1/(2^m)^8 := rfl
  refine ⟨l,le_rfl,n,?_⟩
  rw [Lens.f,n,h]
  constructor <;> growth [hm,musicBits_le m]

private lemma long (hm : (2:ℝ)^2048 ≤ m) (hs : s.Room) (h : (2:ℝ)^m ≤ s.u) :
    Specs (s.u^500) s.A s.d m (s.d * s.u^1000000) s.u (3/s.u^10) (10/s.u^9) := by
  rw [hs.wide]
  constructor <;> growth [hm,h,hs.few,musicBits_le m]

lemma planned (hm : (2:ℝ)^2048 ≤ m) :
    ∃ (l : Lens) (S : ℝ), l.gap ≤ 0.0005 ∧
      ∀ s : Spin, s.Room → S ≤ s.u → ∃ sh lg p, Plan m s l sh lg p := by
  obtain ⟨l,g,n,L⟩ := short hm
  refine ⟨l, 2^m,g, fun s hs h => ?_⟩
  have k : m ≤ s.k := by growth [hm,h,hs.fine]
  let p : Pen :=
    ⟨1, 1/(s.u^500)^8 / (s.k:ℝ)^8 / 2^s.k, by norm_num, by growth [hm,h,k]⟩
  have mesh : p.mesh = 1/(s.u^500)^8 / (s.k:ℝ)^8 / 2^s.k := rfl
  obtain ⟨sh,r,f⟩ := L.room (k := s.k) p (by growth [hm,h,k,mesh])
  obtain ⟨lg,r',f'⟩ := (long hm hs h).room (k := s.k) p (by growth [hm,h,k,mesh])
  refine ⟨sh,lg,p,⟨r,r',?_,?_⟩,rfl,by growth [hm,h,k,mesh],k,f,f',fun i hi ik =>
    ⟨_, (rising hm hi).room p (by growth [hm,h,hi,ik,mesh])⟩⟩
  · growth unfold [Lens.f] [n,hm,h,l.pos,hs.fine]
  · growth [hm,h,hs.few,hs.fine,hs.wide]

end Breaker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
