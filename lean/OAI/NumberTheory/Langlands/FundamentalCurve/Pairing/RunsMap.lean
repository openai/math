module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Runs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignMap

/-! # Transport runs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k] {n n' : ℕ} {K K' : Kit k}
variable {D D' : Display k} {P P' : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
variable {L : Orders D P} {L' : Orders D' P'} {X : D.Test} {X' : D'.Test}
  {b : Bunch K.G.Z n} {b' : Bunch K'.G.Z n'}
  {F : Panel K b X.base.unop} {F' : Panel K' b' X'.base.unop}
  {m : Metering K} {m' : Metering K'}
variable {s : L.S} {s' : L'.S} {g : X.base.unop ⟶ X'.base.unop} {φ : P →ₗ[ℝ] P'}
  {r : Shift K K' b b'} {t : K.T n} {x : K.TRaw b} {p e ρ : P}
  {E : Trop k (L.O s X)} {ε : ℝ}

variable [Lattice P] [Lattice P'] [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P'] [L'.Law]
variable [NeZero n] [NeZero n'] [Points.HeightAPI k]
variable {d : Deco X.base.unop} {R : Reach L X d}
variable {d' : Deco X'.base.unop} (R' : Reach L' X' d')
variable {ε : ℕ → ℝ} {z : ℕ → Trop k d.Mer}

lemma Running.map (h : Running F m R s ρ ε t p z)
    (v : m.Valid) (v' : m'.Valid) (a : F.Maps F' r g) (w : r.Metered m m')
    (u : TestMap L X L' X' g φ s s') (hn : 0 ≤ φ ρ) (f : d.Hom d' g) :
    Running F' m' R' s' (φ ρ) (fun i => max 1 (K.weight r.z) * ε i)
      (r.pullT t) (φ p) (fun i => Trop.map f.merMap.hom (z i)) where
  nonneg := hn
  fits := u.fit h.fits
  pos i := mul_pos (one_pos.trans_le (le_max_left ..)) (h.pos i)
  lim := by simpa using h.lim.const_mul (max 1 (K.weight r.z))
  approx i := by
    obtain ⟨_,b,e⟩ := h.approx i
    have b' := b.map v v' a w u
    rw [map_smul] at b'
    refine ⟨_, b'.mono ((u.fit h.fits).smul _) ?_ ?_, by rw [R.eval_map R' f, e]⟩
    · exact smul_le_smul_of_nonneg_right
        (le_mul_of_one_le_left (h.pos i).le (le_max_left ..)) hn
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) (h.pos i).le

lemma Runs.map (h : Runs F m R t p z)
    (v : m.Valid) (v' : m'.Valid) (a : F.Maps F' r g) (w : r.Metered m m')
    (u : ∀ s, ∃ s', TestMap L X L' X' g φ s s') (hφ : Monotone φ) (f : d.Hom d' g) :
    Runs F' m' R' (r.pullT t) (φ p) (fun i => Trop.map f.merMap.hom (z i)) := by
  obtain ⟨s,_,_,h⟩ := h
  obtain ⟨_,u⟩ := u s
  exact (h.map R' v v' a w u ((map_zero φ).symm.le.trans (hφ h.nonneg)) f).runs

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
