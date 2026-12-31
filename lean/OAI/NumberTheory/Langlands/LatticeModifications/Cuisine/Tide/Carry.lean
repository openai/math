module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Carry unary paths to a larger face.

No claim of preserving Hardy: enlarging can change allowed sprays.
This lemma is for paths with no Hardy condition.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
open PIT Emission Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {x : Years K S} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {m n : S.Records}
  {F G : Face}

/-- Enough of campaigns on each side of a Rise for carrying paths. -/
structure Carries (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (G : Face) (n : S.Records) : Prop where
  follows : Follow (m.station U F) (n.station U G) id
  collars : Collars x U m n
  cal : ∃ v, Calories (m.station U F) (x.lamp m) v
  cal' : ∃ v, Calories (n.station U G) (x.lamp n) v

lemma Rise.carries (r : Rise U F m G n) (h : Primed U p s F m)
    (k : Primed U p s G n) : Carries x U F m G n :=
  ⟨r.follow k, r.collars h k, h.calories.imp (fun _ hv => hv.1),
    k.calories.imp (fun _ hv => hv.1)⟩

namespace Carries
variable (r : Carries x U F m G n) {a b : Batch (x.machine m).N}
include r


variable {w : Qty}

omit r in
private lemma reprint : Reprint (N := x.machine n) U id a a :=
  Filter.Eventually.of_forall fun _ _ h => h

lemma room (p : Swarm (m.station U F) w a) :
    HasRoom U (x.lamp n) a := by
  obtain ⟨v, cal⟩ := r.cal
  obtain ⟨c,hc⟩ := cal.hasRoom p
  refine ⟨c, ?_⟩
  filter_upwards [hc,r.collars.climbs (homes_shoal p.toShoal)] with i h e
  rw [e] at h
  exact h

lemma swarm (p : Swarm (m.station U F) w a) :
    Swarm (M := x.machine n) (n.station U G) w a := by
  obtain ⟨v,cal⟩ := r.cal'
  exact r.follows.swarm reprint cal p (r.room p)

lemma swell {y mark c} (p : Swell (x.machine m) (m.station U F) w a y mark c) :
    ∃ c', Swell (x.machine n) (n.station U G) w a y mark c' := by
  obtain ⟨v,cal⟩ := r.cal'
  exact cal.exists_swell
    (r.follows.clear reprint p.marked.toClear)
    (r.follows.regular reprint p.marked.regular)
    (r.follows.white p.white)
    (r.follows.badge reprint p.marked.allowed p.marked.badge)
    (r.room (p.swarm le_rfl))

lemma current [Serre.Available.{0}] {i firm}
    (h : Current (m.station U F) (x.lamp m) firm
      (Swarm (m.station U F) w) a b i)
    (ha : climbs x m n U a) (hb : climbs x m n U b) :
    Current (n.station U G) (x.lamp n) False (Swarm (n.station U G) w)
      a b ((climb ha).symm.trans (i.trans (climb hb))) := by
  induction h with
  | @edge a b i p q e =>
    apply Route.edge (r.swarm p) (r.swarm q)
    obtain ⟨f,hf,-⟩ := e
    have a₀ := homes_shoal p.toShoal
    have b₀ := homes_shoal q.toShoal
    obtain ⟨g,t⟩ := r.collars.clone a₀ b₀ f
    refine ⟨g, ?_, False.elim⟩
    change _ = (climb ha).inv ≫ₐ i.hom ≫ₐ (climb hb).hom
    erw [← hf, r.collars.square a₀ b₀ t, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
    rfl
  | @symm a b i _ ih =>
    convert Route.symm (ih hb ha) using 1
    exact IsoA.ext (by simp)
  | @trans a b c i j h _ ih jk =>
    have e := r.collars.climbs (homes_shoal h.ends.2.toShoal)
    convert Route.trans (ih ha e) (jk e hb) using 1
    simp only [IsoA.trans_assoc]
    let k := climb e
    erw [← IsoA.trans_assoc k, IsoA.self_trans_symm, IsoA.refl_trans]

end Carries
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
