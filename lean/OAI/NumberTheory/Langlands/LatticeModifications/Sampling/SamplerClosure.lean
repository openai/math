module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HarvestSampler
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SamplerProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ExchangeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BillingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.ChinookClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar.Backlight

/-!
# Sampling theorem
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open scoped AG.Concrete

public local instance acousticChow (G : Ground) : ChowField G.k := chowField G.k G.p

attribute [local instance]
  Ground.meadowQPTheorem landAPI

public theorem harvestSampler
    {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} (r : Reading D O) (N : Precision S)
    {d : ℕ} {s : M.deck.special.gd.Pixel} (H : Hasse s d)
    (Z : Set (M.deck.space F.ring))
    (setup : CutSetup r N H Z) :
    ∃ k : Ledger H r, HarvestSampling N Z k := by
  have := billingAPI R
  have := exchangeTheorem R
  have := plateauAPI R
  obtain ⟨P,v,h⟩ := Model.modeling setup.valid setup.loose
  exact harvestSampler_of Scene.boxChordAPITheorem setup v P fun _ ct => h ct

public theorem sampler
    {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {F : FieldOver R.toGround} {D : Setting R}
    (M : Model O T) (r : Reading D O) (N : Precision S)
    (d : ℕ) (s : M.deck.special.gd.Pixel) (L : EPicR s.gd)
    (Z : Set (M.deck.space F.ring)) (wt : PlaqueRoot D.plaques → ℝ) (I : ℝ)
    (setup : WallSetup M r N d s L Z wt I) :
    WallSampling M r N d s L Z wt I := by
  rcases setup with ⟨v,l,h,n,p,g,⟨H,hp,hb,rfl⟩,hr,ht,i⟩
  obtain ⟨k,kf,ks⟩ := harvestSampler r N H Z ⟨v,l,h,n,p,g,hp,hb,hr,ht⟩
  have e : I = k.integral wt := k.budget i
  subst e
  obtain ⟨_,_,_,_,w,_⟩ := i
  constructor
  · intro C ct t ξ x ε y
    obtain ⟨c,a,c0,ca,f⟩ := kf ct t ξ x ε y
    exact ⟨c,a,c0,ca,f.mono fun _ e => e.imp fun _ h => h wt w.nonneg⟩
  · intro t p C ξ x ε y
    obtain ⟨c,a,B,c0,ca,f⟩ := ks t p C ξ x ε y
    exact ⟨c,a,B,c0,ca,f.mono fun _ e C ct g l n =>
      (e C ct g l n).imp fun _ h => h wt w.nonneg⟩

public theorem altitudeSampler {R : Roster} (S : Shape R) :
    ∃ l, ∀ m ≥ l, S.Altitude m := by
  have := Concrete.orbitLaw S
  exact S.altitude

/-- Saturate locations. Applying the theorem with the returned Z', one can test
with location using *some* framing in Z. -/
public theorem clings_reframe
    {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {T : Trait S}
    {F : FieldOver R.toGround} {M : Model O T} {N : Precision S}
    {s : M.deck.special.gd.Pixel} {Z : Set (M.deck.space F.ring)}
    (valid : M.Valid) (loose : M.Loose N) (tube : M.deck.Clings Z s) :
    ∃ Z', M.deck.Clings Z' s ∧
      ∀ {D : Setting R} {r : Reading D O} {C : Scene S F}
        (ct : M.deck.Activation r C), Tuned ct N →
        ∀ (d : D.Stone) (f g : C.Framed), f.strings = g.strings →
          ct.pt d g 0 ∈ Z → ct.pt d f 0 ∈ Z' := by
  have := ultraChartedTheorem R.k
  obtain ⟨P,v,compat⟩ := Model.modeling valid loose
  have firm := v.firm rfl
  refine ⟨P.backlight Z, P.clings_backlight v.charted
    ((s.closed_inc firm.sp).comp firm.closed) tube, ?_⟩
  intro D r C ct tune d f g e m
  obtain ⟨u,hu⟩ := Scene.Framed.exists_act e
  obtain ⟨a,h,rfl⟩ := (C.clutch ct.scene).changeActor_surj u
  obtain ⟨w,o,t,-⟩ := (compat ct tune).1 d
    (show (World.plain C).has f 0 _ from rfl)
    (show (World.plain C).has g 0 _ from e) h hu
  exact ⟨w,o,t.symm ▸ m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
