module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.MusicAct

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {A B : R.Alg} {d : Dock R.p A} {i : R.I} {k : ℕ}
    {a : Mosaic (S.profile i).word}

variable [PerfectRing A R.p]
  {z : d.A} {x x' : (S.profile i).VertexData d.A}
  {h : Cleared a z x} {h' : Cleared a z x'}
  {γ δ : Glow d k}
  {t : (S.profile i).Panel → d.A} (J : (S.profile i).Actors t) (hz : ∀ j, t j = z)
  (hx : x' = J.act (d.pulse R.σ) x)
  (hw : ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) (hr),
    δ f hr * Gauge.map (JetRing.of.comp (d.special f.hom.toRingHom hr)) J.close = γ f hr)
include hz hx hw

lemma Tune.act {g g'} (r : Tune h γ g) (r' : Tune h' δ g') :
    g' * Gauge.map (d.token k).pay J.close = g := by
  let u := g * (Gauge.map (d.token k).pay J.close)⁻¹
  have e : u * Gauge.map (d.token k).pay J.close = g := inv_mul_cancel_right ..
  suffices Tune h' δ u from (r'.eq this).symm ▸ e
  refine ⟨h.act_root k R.σ h' J hz hx g e r.root,?_⟩
  intro B _ f hr
  have m : (d.exit k f.hom.toRingHom hr).comp (d.token k).pay =
      JetRing.of.comp (d.special f.hom.toRingHom hr) :=
    RingHom.ext fun _ => d.exit_pay ..
  unfold u
  rw [map_mul, map_inv, r.agrees, ← Gauge.map_comp_apply, m, ← hw, mul_inv_cancel_right]

lemma Spark.act
    {C : Type} [CommRing C] {p : d.Slip k →+* C}
    {s s' : Stave (S.profile i) a C}
    (hs : Spark h γ p s) (hs' : Spark h' δ p s')
    (hp : p ((d.token k).pay z) = 0) :
    s.Encore s' ∧ ∀ b, s'.brow b *
      send (p.comp (d.token k).pay) (Actors.left (d.pulse R.σ) (b.val.vertex 0) J b.val.factor)
      = s.brow b := by
  obtain ⟨g,r,rfl⟩ := hs
  obtain ⟨g',r',rfl⟩ := hs'
  have e := r.act J hz hx hw r'
  exact ⟨h.encore_act k R.σ h' J hz hx g p e hp, h.brow_act k R.σ h' J hz hx g p e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
