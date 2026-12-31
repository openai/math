module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI

/-! Applying rate transport to a payload skiff. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG Space _root_.CategoryTheory Shape
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} [S.RateAPI] {D : Setting R} {O : Layer S}
  {M : Farm O}

lemma Fertile.follows {d} (h : M.Fertile d) [NeZero O.level]
    (r : Reading D O) (ho : O.Valid) (θ) :
    Follows D fun ν => M.mint d θ (r.rate ν) := by
  have e (ls) (i : Fin (M.rowTable d).size) : ∃ g, ∀ ν, D.Balanced ν → (M.mint d θ (r.rate ν)).mass ls i = ν g := by
    by_cases hl : ls.length = d
    · obtain ⟨g,hg⟩ := RateAPI.probe r ho (ls := ls)
        ⟨h.stage,h.spdim,by rw [hl],by simp [h.port]⟩ (M.depositCell d θ i)
      refine ⟨(d.factorial : ℝ)⁻¹ • g, fun ν hν => ?_⟩
      erw [M.mint_mass _ _ _ _ hl,hg ν hν,map_smul,smul_eq_mul,mul_comm,← div_eq_mul_inv]
    · exact ⟨0, fun ν _ => by rw [map_zero]; exact ite_eq_right hl⟩
  choose g hg using e
  exact ⟨Fin _,inferInstance,(M.rowTable d).row,g,fun ν hν =>
    ⟨Equiv.refl _,fun _ => rfl,fun ls i => hg ls i ν hν⟩⟩

namespace Skiff.Valid
variable {P : Payload R.k} {W : M.Skiff P}

lemma follows (h : W.Valid) (r : Reading D O) :
    Follows D fun ν => W.revenue (r.rate ν) := by
  have : NeZero O.level := ⟨h.high.ne'⟩
  exact h.fertile.follows r h.layer _

variable [BrookeAPI R]

lemma minted (h : W.Valid) (r : Reading D O) {ν} (hν : D.Balanced ν) :
    (W.revenue (r.rate ν)).Minted (S.dim + P.dim) W.current (r.rate ν) := by
  have : NeZero O.level := ⟨h.high.ne'⟩
  exact h.facts.minted (RateAPI.rated r h.layer hν).valid

lemma preserves_rate {O' : Layer S} {N : Farm O'} {W' : N.Skiff P}
    (h : W.Valid) (h' : W'.Valid) (f : N.Map M)
    (base : f.map ≫ W.base = W'.base ≫ f.layer.map)
    (view : f.map ≫ W.view = W'.view)
    (he : f.layer.e = 1)
    {r : Reading D O} {r' : Reading D O'}
    (hr : f.layer.Reads r' r)
    {ν} (hν : D.Balanced ν) (d : ℝ) :
    f.transplant.Preserves d d (W.revenue (r.rate ν)) (W'.revenue (r'.rate ν)) := by
  have : NeZero O.level := ⟨h.high.ne'⟩
  have : NeZero O'.level := ⟨h'.high.ne'⟩
  exact h.preserves h' f he base view (h.minted r hν).valid (h'.minted r' hν).valid
    (RateAPI.rises _) (RateAPI.rise h.layer h'.layer hr hν) d

lemma nominal_rate [S.WeightLaw] (h : W.Valid) {Y : P.Pier S O.level} (hy : Y.Valid)
    (a : W.Readout Y) (L : EPicR Y.gd) (hp : L ∈ Cup.port Y.gd)
    (r : Reading D O) {ν} (hν : D.Balanced ν) :
    (W.revenue (r.rate ν)).gross (EPicR.pull a.actor L) =
      ν 1 * ((S.rawDegree _).cup.app Y.gd Y.base (List.replicate (S.dim + P.dim) L) Y.water /
        (S.dim + P.dim).factorial) := by
  have : NeZero O.level := ⟨h.high.ne'⟩
  rw [← mul_div_assoc,
      ← h.nominal hy a (h.minted r hν).valid (S.weight _).valid (RateAPI.raw r h.layer hν)
        _ (by simp) (fun x hx => (List.mem_replicate.mp hx).2 ▸ hp),
      List.map_replicate]
  rfl

end Skiff.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
