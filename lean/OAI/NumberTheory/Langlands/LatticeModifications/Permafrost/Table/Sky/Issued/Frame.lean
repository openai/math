module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.OrbAPI
import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Make a coin from a duet

Tool for engraving: with a choice of duet grid one knows exactly the
glint tiles one has to capture; tube membership and readiness
(at positive height) then furnish `Fits`. See `../../../../Pair/Illum/Orb/Beam` for
the existential version of this step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued

open Supply Pair Illum DG Exchange Borealis PIT
open scoped Ac

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l₀ : S.Scope p} {g₀ : Rise l₀ Unit}
    {I : Type} {U : UFrame I} {f : Starlight}
    [Serre.Available.{0}] [Db.Law]

variable {T : Table g₀ f U} {H : T.Sky}

variable (h : H.Issued) {e : Spool f U} (x : T.X e) (u : T.XP e H.x)
    {w v : Qty} (wx : x.allows w) (wu : u.allows w 0) (vv : T.F.White v)
    (j : Duet f U T.F T.recd T.c H.x.k T.a (T.F.light T.s) w 0 v)
    (pl : Pair.Plate (T.F.light T.s) 0) (z : ℚ)

def coin : Glint x.finder u.finder u.lens x.scope u.scope :=
  have sx := (j.bare.safe h.dayX.routes x.isOpen wx vv).on pl
  have su := (j.paid.safe h.nightX.routes u.isOpen wu (XP.live_zero h.aperture vv)).on pl
  ⟨_, _, _, j, pl, sx, su,
    fun i => (j.wall_iso x.finder u.finder u.lens sx su rfl (h.nightX.wax _) i).iso.symm,
    fun _ => rfl, j.bare.price z⟩

lemma coin_fits (pos : 0 < z) (ready : pl.Ready z) (tube : j.bare.price z ∈ T.F.cone.tube) :
    (h.coin x u wx wu vv j pl z).Fits := by
  let g := h.coin x u wx wu vv j pl z
  refine ⟨tube, ⟨_, pos, ready, rfl⟩, ?_⟩
  exact (h.dayX.movie x.finder).fits j.bare.toBeamlet x.finder.lens g.safe
    ⟨_, pos, ready, tube, (Price.Close.refl _).mono (by norm_num)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
