module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bring

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace Ordnance.Offer

/-- Transport of an earlier recipe to a later pricing year,
through one leg independent of plaque. -/
structure Carry (A : Ordnance S) {B : Ordnance T}
    (u : (A.usingLabels B.D).Offer σ) (v : B.Offer τ)
    (f : Chord (A.usingLabels B.D) σ B τ) (s : ℤ)
    (p : B.D.CoinProbe → Prop) where
  map : u.q.Map v.q
  base : map.base = f.width
  good : map.Good
  lit : map.Lit
  script : (good.deskHom v.healthy).script u.script = v.script
  subway : map.Subway
  runs (δ) {x} : p x → ∀ ⦃a b⦄, a.Available → b.Available → f.call a b →
    ∀ D, (v.test (δ+s) x.plaque).val.run b (map.fee D) = (u.test δ x.plaque).val.run a D
  reserved (δ) {x} : p x →
    f.Reserved (u.test δ x.plaque).book (v.test (δ+s) x.plaque).book map

namespace Carry

variable {u w : (A.usingLabels B.D).Offer σ} {v : B.Offer τ}
    {f : Chord (A.usingLabels B.D) σ B τ} {s : ℤ} {p : B.D.CoinProbe → Prop}
    (l : Carry A u v f s p)


def narrow {q} (le : ∀ ⦃x⦄, q x → p x) : Carry A u v f s q :=
  { l with
    runs := fun δ _ h => l.runs δ (le h)
    reserved := fun δ _ h => l.reserved δ (le h) }

def after (k : Carry (B := A.usingLabels B.D) (A.usingLabels B.D) w u (.refl (A.usingLabels B.D) _) 0 p) :
    Carry A w v f s p where
  map := l.map.comp k.map
  base := by
    change l.map.base.comp k.map.base = _
    rw [l.base,k.base]; rfl
  good := l.good.comp k.good
  lit := l.lit.comp k.lit k.good
  script := by
    rw [l.good.deskHom_comp k.good u.healthy, Desk.Hom.script_comp, k.script, l.script]
  subway := .comp l.subway k.subway
  runs δ _ h _ _ ha hb hf D := by
    refine (l.runs δ h ha hb hf _).trans ?_
    have e := k.runs δ h ha ha rfl D
    rw [add_zero] at e
    exact e
  reserved δ _ h := by
    have e := k.reserved δ h
    rw [add_zero] at e
    exact (l.reserved δ h).after e

def leg (δ) {x} (h : p x) :
    (u.test δ x.plaque).val.Leg (v.test (δ+s) x.plaque).val f.call f.width :=
  ⟨l.map,l.base,l.good,l.lit,fun ha => l.runs δ h ha⟩

variable {P : B.D.Batch} (q : ∀ i, p ⟨P.V i,P.plaque i⟩)
  {K : Finset ℤ} {t : ℤ}

def atReq (i : P.I × K) :
    (u.request P K (t-s) i).val.Leg (v.request P K t i).val f.call f.width :=
  ⟨l.map,l.base,l.good,l.lit,by
    intro a b ha hb e D
    have r := l.runs (i.2.val + (t-s)) (q i.1) ha hb e D
    rw [add_assoc, sub_add_cancel] at r
    exact r⟩


variable {b : B.ChartBook τ} {Y} {h : b.shelf.Active Y} (a : v.House P K t b h)

def serve : u.Serve P K (t-s) f b h :=
  fun i => ⟨(l.atReq q i).thenEq (a i).leg,
    Chord.Reserved.thenEq (by
      have r := l.reserved (i.2.val + (t-s)) (q i.1)
      rw [add_assoc,sub_add_cancel] at r
      exact r) (a i).reserved⟩

lemma serves (i) : (l.serve q a i).load = (a i).load := by
  change ((l.atReq q i).thenEq _).hom.script _ = _
  erw [Quote.Leg.hom_thenEq, Desk.Hom.script_comp]
  change (a i).leg.hom.script ((l.good.deskHom v.healthy).script u.script) = _
  rw [l.script]
  rfl

lemma samePlate {N : Type*} [AddCommMonoid N] [Module ℂ N] (c)
    (read : (b.q Y).desk.Script → N) :
    plate (l.serve q a) c read = plate a c read := by
  simp [plate,serves]


include l in
lemma carries {y tag r} (c : u.q.dir.Cheap u.script tag r (u.q.dir.old.vec y)) :
    v.q.dir.Cheap v.script tag r (v.q.dir.old.vec (rx f.width y)) := by
  have e := c.pass_old (l.good.pass u.healthy v.healthy)
  rw [l.script,l.base] at e
  exact e

end Carry
end Ordnance.Offer
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
