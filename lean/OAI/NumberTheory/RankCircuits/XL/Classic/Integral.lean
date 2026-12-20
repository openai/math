module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Period
public import OAI.NumberTheory.RankCircuits.XL.Classic.Music
public import OAI.NumberTheory.RankCircuits.XL.Auto.Symbol

/-! Cusp integration into symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Tone

def bars : Tone →ₗ[ℂ] Paths ℂ where
  toFun f := Paths.of (etudes f)
  map_add' f g := by ext; simp; abel
  map_smul' c f := by ext; simp [mul_sub]

theorem bars_apply (f : Tone) (x y : P) : bars f x y = etudes f y - etudes f x := rfl

theorem Cusp.bars_move {f : Tone} (hf : f.Cusp) (g : QG) :
    bars (g • f) = g • bars f := by
  ext x y
  rw [Paths.shift_apply, bars_apply, bars_apply, hf.etudes_eq, (hf.move g).etudes_eq,
    hf.edge_move, hf.edge_move _ x, inv_inv, add_sub_add_left_eq_sub]

open scoped OnePoint in
theorem Cusp.bars_detect {f : Tone} (hf : f.Cusp) (h : bars f = 0) : f = 0 := by
  apply hf.eq_zero; funext x
  simpa [bars_apply, hf.etudes_eq, hf.edge_infty] using congrFun (DFunLike.congr_fun h ∞) x

end Tone

namespace Music

theorem exists_periods : ∃ l : Music →ₗ[ℂ] Symb ℂ, ∀ f : Music, Cusp f →
    ∀ k, l f k = Tone.bars (f k) := by
  let l : cuspSpace →ₗ[ℂ] Symb ℂ := {
    toFun f := {
      toFun k := Tone.bars ((f:Music) k)
      equivariance g k := by
        rw [Sect.equiv, Tone.Cusp.bars_move (f.2 k)]
      smooth := (f:Music).smooth.mono fun _ h k => congrArg Tone.bars (h k)
    }
    map_add' f g := Sect.ext fun _ => map_add Tone.bars _ _
    map_smul' c f := Sect.ext fun _ => map_smul Tone.bars _ _ }
  obtain ⟨l',h⟩ := l.exists_extend
  exact ⟨l', fun f hf k => DFunLike.congr_fun (DFunLike.congr_fun h ⟨f,hf⟩) k⟩

/-- Cusp integration. Arbitrary linear extension. -/
def periods : Music →ₗ[ℂ] Symb ℂ := exists_periods.choose

namespace Cusp
variable {f : Music}

theorem periods_apply (hf : Cusp f) (k) : periods f k = Tone.bars (f k) :=
  exists_periods.choose_spec f hf k

theorem periods_move (hf : Cusp f) (k : GA) : periods (k • f) = k • periods f :=
  Sect.ext fun g => by rw [(hf.move k).periods_apply, Sect.shift_apply, Sect.shift_apply, hf.periods_apply]

theorem periods_detect (hf : Cusp f) (h : periods f = 0) : f = 0 :=
  Sect.ext fun k => (hf k).bars_detect (by rw [← hf.periods_apply, h]; rfl)

end Cusp
end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
