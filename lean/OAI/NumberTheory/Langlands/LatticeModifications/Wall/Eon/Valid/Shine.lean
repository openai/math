module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light

/-!
# Shining by admissible sector tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Eon.Valid

variable {R : Roster} [ReelBase R] {S : Shape R} {D : Setting R}
  {a : ℕ} {q : Eon} {h : q.Valid S a}
  {i : R.I} {α : Type}

variable [Subsingleton R.I] [S.SirenLaw] [Finite α]
  {x : D.Dye α}

open Classical in
omit [Finite α] [ReelBase R] in
lemma glow_iff (hx : h.Clear x) (p : Scan D (h.reed i α)) :
    (h.detector i).Glow (h.cellar i x.mass) x.hue p ↔ h.Shines i x p := by
  have key (s : (h.piece i).Pt) d c :
      (if s ∈ h.cellar i x.mass then x.hue d else none) = some c ↔
        h.sector i s = x.mass ∧ d ∈ x.hit c := by
    split
    · next hs => exact hx.hue_iff.trans (and_iff_right hs).symm
    · next hs => exact iff_of_false (by simp) (fun ht => hs ht.1)
  constructor
  · intro g A _ ha b z hz d c t
    let w := p.pick b.inspector d
    have e : (S.atlas q.l).map (𝟙 _) (palette.read w).base =
        (h.project i).app z :=
      ((S.atlas _).map_id _).trans ((p.base ..).trans hz.low)
    refine (palette.picked_iff ha t e).trans ?_
    rw [g ha b z hz d e t, ←hz.sector]
    exact key ..
  intro g A _ ha b z hz d e t
  change h.Named i b z at hz
  apply Option.ext
  intro c
  rw [←palette.picked_iff ha t e, g ha b z hz d c t, ← hz.sector]
  exact (key ..).symm

lemma shines_one (hx : h.Clear x) : ∃! p, h.Shines i x p :=
  (existsUnique_congr (glow_iff hx)).mp
    (((ReelBase.clear h i).law (h.detector i) |>.glow
      (h.cellar_clopen ..) (h.cellar_stable i x.mass)
      ⟨hx.hue_lc, fun _ hj => hx.hue_fixed _ hj⟩
      (fun _ hj _ => hx.hue_unique (h.prox_border _ _ hj))))

lemma shines_light (hx : h.Clear x) : h.Shines i x (h.light i x) :=
  Classical.epsilon_spec (shines_one hx).exists

lemma light_blank {y : D.Dye α} (hx : h.Clear x) (hy : h.Clear y)
    (nx : x.mass ∉ R.band a) (ny : y.mass ∉ R.band a) :
    h.light i x = h.light i y := by
  refine (shines_one hx).unique (shines_light hx) ?_
  intro B _ hB b z hz d c t
  rw [shines_light hy hB b z hz d c t, ← hz.sector]
  exact iff_of_false
    (fun ht => ny (ht.1 ▸ h.sector_band ..))
    (fun ht => nx (ht.1 ▸ h.sector_band ..))

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
