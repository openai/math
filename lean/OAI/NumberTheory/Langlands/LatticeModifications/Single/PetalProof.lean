module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.Small

/-!
# Activation of petal cache
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open PIT Supply Emission Cuisine Tide Stereo Filter

open DG Pair Pair.Illum Exchange.Borealis

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} {F G : Face}

private lemma plays [Auctioneer] (h : S.Stock) {e}
    (x : S.left S.t.fx e) (y : S.right S.t.fy e) : (S.deal x y).Plays S.bank :=
  Auctioneer.bare h.ready h.inert h.sound h.active h.good h.punch h.up h.up
    x.mount y.mount x.isOpen y.isOpen fun i j =>
      have w := (strait_avenue h.sound).sum i.ok.sel j.ok.sel
      ⟨w,w⟩

variable [CoreLaw] (h : S.Stock)
include h

private lemma day (p : Primed U S.p S.s F S.m) : Daytime f U F S.m S.c S.s :=
  CoreLaw.day h.inert p.age.choose_spec _

variable [Coast] [NarrowAPI]

private lemma narrow (l : Petal S.σ.left F) (r : Petal S.σ.right G) :
    (S.cut F G).Stock := by
  have e := (day h h.ready.l).spool.some
  have pair := wings_leaf h.sound l r
  have snd := wings_sound h.sound l r
  have w := wings_wide h.sound l r
  have high : Async (S.m.station U _) (bud _ F G) S.r _ := pair.wavy w h.high
  refine
    { inert := h.inert
      sound := snd
      up := h.up
      ready := pair.ready h.ready
      active := NarrowAPI.active h.ready pair snd w ⟨h.active.live,h.active.kept⟩ high
      high := high
      good := pair.whole.good w h.good
      punch := ?_ }
  refine Punch.thin ?_ w
  exact pair.punch h.ready h.inert e.toEcho h.good h.active.switching h.punch

public theorem petalProof [Auctioneer] : S.PetalCache := by
  have ld : ∀ {F}, Petal S.σ.left F → Daytime f U F S.m S.c S.s :=
    fun p => day h (p.leaf.primed h.ready.l)
  have rd : ∀ {F}, Petal S.σ.right F → Daytime f U F S.m S.c S.s :=
    fun p => day h (p.leaf.primed h.ready.r)
  refine ⟨h,narrow h,ld,rd,?_,?_,?_⟩
  · intro F l e
    have g := narrow h l (full_right h.sound)
    exact (Stall.exists_bare g.inert g.sound g.ready e).1
  · intro G r e
    have g := narrow h (full_left h.sound) r
    exact (Stall.exists_bare g.inert g.sound g.ready e).2
  · intro F G l r e x y
    exact plays (narrow h l r) x y

end

end OAI.NumberTheory.Langlands.LatticeModifications.Single
