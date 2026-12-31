module

public import OAI.NumberTheory.Langlands.Palm

/-! # Running a strip along a folio -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open ArithmeticShtukas.Galley PIT Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {K : Ac} [Tensor K] {I J : Type} {x : Lot K I} {y : Lot K J}

abbrev Lot.Flow (x : Lot K I) p q :=
  x.cruise.Active (x.cruise.wire p) (x.cruise.wire q)

abbrev Lot.halo (x : Lot K I) {p q} (f : x.Flow p q) (i : I) :
    Mor (x.v.obj p i) (x.v.obj q i) :=
  (x.v.lamp i).eye.map (f i)

namespace Projector.Strip

variable {b : x.U.Branch y.U} (H : Helm x.cruise y.cruise b)
    {u : (galleyProjector H).Band}
    {p q : Batch x.M.N} {p' q' : Batch y.M.N}

def Flag (s : Strip u p p') (r : Folio H p p') :=
  ∀ᶠ i in x.U.f, ∀ h hi, r.row i h = s.pkt i hi

theorem flag_folio (s : Strip u p p') : s.Flag H (s.folio H) :=
  .of_forall fun _ _ _ => folio_row ..

theorem flag_seed (v) :
    (u.seed v).Flag H (H.seed v).box :=
  .of_forall fun _ _ _ => rfl

namespace Flag

variable {H} {r : Folio H p p'} {r' : Folio H q q'}
    {s : Strip u p p'} {t : Strip u q q'}

theorem mul (a : s.Flag H r) (d : t.Flag H r') :
    (s.mul t).Flag H (r.mul r') := by
  filter_upwards [a, d] with _ c e
  intro h hi
  exact congrArg₂ Lens.Pkt.mul (c h hi) (e h hi)

theorem trades (a : s.Flag H r) (d : t.Flag H r')
    {f g} : s.Trades t f g ↔ r.Trades r' (f.tape x.v.mask) (g.tape y.v.mask) := by
  constructor
  · intro m
    filter_upwards [u.large, a, d, m] with i hi c e n
    intro h
    rw [c h hi, e h hi]
    exact n hi
  · intro m
    filter_upwards [H.fair, a, d, m] with i h c e n
    intro hi
    rw [← c h hi, ← e h hi]
    exact n h

theorem tape (a : s.Flag H r) (d : t.Flag H r')
    {f : Tape x.M p q} {g : Tape y.M p' q'} :
    s.Trades t f.mx g.mx ↔ r.Trades r' f g :=
  a.trades d

variable (plug : (galleyProjector H).Plugged)

omit [Serre.Available] in
private theorem halo_heq (i) (f : x.Flow p q)
    {p' q'} {f₀ : (x.M.bench i).Arr (x.M.wire i p') (x.M.wire i q')}
    (e : p' = p i) (d : q' = q i) (h : f₀ ≍ f i) :
    (x.v.lamp i).eye.map f₀ ≍ x.halo f i := by
  subst e d h
  rfl

theorem sail (a : s.Flag H r) (d : t.Flag H r')
    {f : x.Flow p q} {k : y.Flow p' p'} {g : y.Flow p' q'}
    (w : r.wire.Sail r'.wire f k g) :
    (s.place plug).Sail (t.place plug) (x.halo f) (y.halo k) (y.halo g) := by
  filter_upwards [u.large, H.fair, a, d, w] with i hi h c e n
  specialize n h
  dsimp only [Folio.wire] at n
  rw [c h hi, e h hi] at n
  obtain ⟨f₀, k₀, g₀, hs, lt, rt⟩ := n
  rw [Lens.sail_iff, Lens.Grade.clasp_via, Lens.Grade.clasp_via] at hs
  unfold Flash.Place.Midd
  rw [s.place_row plug _ hi, t.place_row plug _ hi]
  refine ⟨_, _, hs.changeLeft (plug.flash_eq i h.good).symm
    (congrArg (x.v.objRow i) (s.left i hi))
    (congrArg (x.v.objRow i) (t.left i hi))
    (halo_heq i f (s.left i hi) (t.left i hi) lt), ?_, ?_⟩
  · filter_upwards [s.right i hi, rt] with j sj wj
    exact halo_heq j k sj sj wj.1
  · filter_upwards [s.right i hi, t.right i hi, rt] with j sj tj wj
    exact halo_heq j g sj tj wj.2

theorem rel (a : s.Flag H r) (d : t.Flag H r')
    {f : x.Flow p q} {g : y.Flow p' q'}
    (w : r.wire.Rel r'.wire f g) :
    (s.place plug).Rel (t.place plug) (x.halo f) (y.halo g) := by
  filter_upwards [u.large, H.fair, a, d, w] with i hi h c e n
  specialize n h
  dsimp only [Folio.wire] at n
  rw [c h hi, e h hi] at n
  obtain ⟨f₀, g₀, hs, lt, rt⟩ := n
  rw [Lens.rel_iff, Lens.Grade.clasp_via, Lens.Grade.clasp_via] at hs
  unfold Flash.Place.Midd
  rw [s.place_row plug _ hi, t.place_row plug _ hi]
  refine ⟨_, hs.changeLeft (plug.flash_eq i h.good).symm
    (congrArg (x.v.objRow i) (s.left i hi))
    (congrArg (x.v.objRow i) (t.left i hi))
    (halo_heq i f (s.left i hi) (t.left i hi) lt), ?_⟩
  filter_upwards [s.right i hi, t.right i hi, rt] with j sj tj wj
  exact halo_heq j g sj tj wj

end Flag

theorem Trades.folio {s : Strip u p p'} {t : Strip u q q'} {f g}
    (h : s.Trades t f g) :
    (s.folio H).Trades (t.folio H) (f.tape x.v.mask) (g.tape y.v.mask) :=
  ((s.flag_folio H).trades (t.flag_folio H)).mp h

end Projector.Strip
end OAI.NumberTheory.Langlands.LatticeModifications.Emission

