module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.PairCharts
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# Reassaying a widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG TriCat Widen Graph Probe Filter

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {s : Lab.Stencil σ ι}
    {G : Graph} {S T : Bedplate L G} {r t c : ℝ}
    {H : Heart} {A : Mint H} {R R' : Roll G (Line ℚ d) H.C} {u : R.Thread R'}
    {f : Light T.C A.metal d} {g : Light S.C A.metal d}
    (x : (R.post A.up).Frame ((T.gen.post f.h).post (A.metal.portrait d).view))
    (y : (R'.post A.up).Frame ((S.gen.post g.h).post (A.metal.portrait d).view))

namespace Roll.Thread.Casing

variable [PrismLaw] {θ : S.C ⟶ T.C} {q : T.gen ⟶ S.gen.post θ.h}

lemma reassay (h : u.Casing) (m : A.Good c) (w : S.Widening T r θ) (k : Pinned q)
    (p : S.PairCharts T r f g) :
    ∃ i : (S.gen.post θ.h).post f.h ≅ S.gen.post g.h,
      (u.post A.up).Through x y ((Rep.postF (A.metal.portrait d).view).map
        ((Rep.postF f.h).map q ≫ i.hom)) := by
  obtain ⟨_, h', e⟩ := h.probe_pin m x y
  obtain ⟨i, rfl⟩ := p.match_rep w k h'.pinned.banding
  exact ⟨i, e⟩

lemma reassay_cuff (h : u.Casing) (m : A.Good c) (w : S.Widening T r θ) (k : Pinned q)
    (p : S.PairCharts T r f g)
    (dx : Light.Draws f (R.post A.up) T.gen) (dy : Light.Draws g (R'.post A.up) S.gen)
    {i} {e b : G.edge i i} (l : u.Wrapped e b) :
    CuffPair (C := T.C.triCat) (T.gen.map e) (q.app i) (T.gen.map b) := by
  obtain ⟨x⟩ := dx
  obtain ⟨y⟩ := dy
  obtain ⟨_, h', hp⟩ := h.probe_pin m x y
  exact p.cuffs w k h'.pinned.banding (h.cast m x y hp l)

end Roll.Thread.Casing

lemma Light.Shines.pairCharts [PricingAPI] [PrismLaw] (m : A.metal.Good)
    (cover : s.Covers L)
    (hf : Light.Shines f L s T.price t) (hg : Light.Shines g L s S.price (r * t))
    (dx : Light.Draws f (R.post A.up) T.gen)
    (high : ∀ i, ∀ᶠ v in probeHigh d, R.live i v) :
    S.PairCharts T r f g := by
  intro i j
  obtain ⟨x⟩ := dx
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((Light.lit x m high i).and (Light.lit x m high j))
  obtain ⟨z, hz, hs, hz'⟩ := hf.narrow m cover a (e := 1/2) (by norm_num)
  refine ⟨_, hs, _, t, -(1/2), (hf hz hs).shows m, (hg hz hs).shows m, ?_⟩
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num]
  exact ⟨hz' _ fun _ h => (ha _ h).1, hz' _ fun _ h => (ha _ h).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications
