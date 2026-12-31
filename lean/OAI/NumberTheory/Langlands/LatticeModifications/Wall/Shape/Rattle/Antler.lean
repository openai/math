module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Shawm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg

/-!
# Tiling over the ordinary test ring and local solution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}

open Exchange

variable {A : Ordnance S} {B : R.Alg}

namespace Spark

variable (o : r.Spark A) (z : r.Hot) (t : R.Coord B) (e : S.inputs B)

/-- The Tile over the test ring itself, where we do our local calculations. -/
def anta : Tile R.p B :=
  (o.tile z t e).map (core.proj R.p B).hom.toRingHom

lemma anta_t :
    (o.anta z t e).t = core.proj R.p B t ^ o.order z.i :=
  map_pow (core.proj R.p B).hom ..

variable {o}

lemma Valid.anta_γ (h : o.Valid) :
    (o.anta z t e).γ = R.unjet B (S.tags ⊤ (A.T.nudge A.N 0 t e) (r.left z.h)) := by
  rw [anta,Tile.map_γ,h.tile_γ]
  exact (R.unjet_of _).symm

lemma Valid.anta_α (h : o.Valid) :
    (o.anta z t e).α = R.unjet B (S.tags ⊤ (A.T.nudge A.N 0 t e) (r.right z.h)) := by
  rw [anta,Tile.map_α,h.tile_α]
  exact (R.unjet_of _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma anta_map (o : r.Spark A) {C : R.Alg} (f : B ⟶ C) :
    (o.anta z t e).map f.hom.toRingHom =
      o.anta z (R.line.map f t) (S.inputs.map f e) := by
  have comp {X Y Z : R.Alg} (p : Tile R.p X) (g : X ⟶ Y) (k : Y ⟶ Z) :
      (p.map g.hom.toRingHom).map k.hom.toRingHom =
        p.map (g ≫ k).hom.toRingHom := by
    rfl
  rw [anta,anta, ← tile_map, comp, comp, core.map_proj]

variable {t e}

lemma Valid.anta_good [PerfectRing B R.p] (h : o.Valid) (k : o.Kindled t e)
    (reg : IsRegular (core.proj R.p B t)) :
    (o.anta z t e).Good where
  reg_t := by rw [anta_t]; exact reg.pow _
  reg_γ := by
    rw [anta,Tile.map_γ,h.tile_γ,map_sub,map_natCast,WittVector.map_teichmuller]
    exact standard_regular _
  reg_α := by
    rw [anta,Tile.map_α,h.tile_α,map_sub,map_natCast,WittVector.map_teichmuller]
    exact standard_regular _
  unit := by
    have rt : IsRegular t := Exchange.reflect_reg
      (core.proj R.p B).hom.toRingHom
      (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).injective reg
    have hu := (h.tile_good z k rt).unit
    have := hu.map (WittVector.map (core.proj R.p B).hom.toRingHom)
    rw [map_sub] at this
    exact this

end Spark -- tile

namespace Hot

variable (z : r.Hot) (x : S.atlas ⊤ B)

/-- The gauge in the tiled exchange. -/
def horn : Gauge R.n R.E (WittVector R.p B) := z.pivot (S.full x)

lemma horn_map {C : R.Alg} (f : B ⟶ C) :
    Gauge.map (WittVector.map f.hom.toRingHom) (z.horn x) =
      z.horn ((S.atlas ⊤).map f x) := by
  rw [horn,horn,S.full_map]
  rfl

lemma horn_coeff :
    Gauge.map WittVector.constantCoeff (z.horn x) =
      z.g (l := ⊤) (by simp) ((S.page ⊤).app x) := by
  have e : WittVector.constantCoeff.comp (R.unjet B) =
      (JetRing.residue (l := ⊤) (by simp)).comp
        (JetRing.map (core.proj R.p B).hom.toRingHom) := by
    ext a
    obtain ⟨w,rfl⟩ := JetRing.of_surjective a
    rw [RingHom.comp_apply,RingHom.comp_apply,R.unjet_of,JetRing.map_of,JetRing.residue_of]
    rfl
  exact congrArg (fun f => Gauge.map f (z.pivot x)) e

end Hot

namespace Spark

variable (o : r.Spark A) (t : R.Coord B) (e : S.inputs B) (x : S.atlas ⊤ B)

def Tusk (z : r.Hot) (d : Square R.n R.E (WittVector R.p B)) : Prop :=
  d.g = z.horn x ∧ d.Valid z.a.x z.a.y (o.anta z t e).γ (o.anta z t e).α

variable {o t e x} [PerfectRing B R.p]

lemma Valid.solution (h : o.Valid)
    (ds : ∀ z, ∃ d, o.Tusk t e x z d) :
    ∃ y, r.Joins (A.T.nudge A.N 0 t e) x y := by
  choose d hd using ds
  suffices ∃ y, r.Joins (A.T.nudge A.N 0 t e) x y ∧
      ∀ i a (hz : (r.tip i).info = some a), r.square hz x y =
        (d ⟨i,a,hz⟩).map (jetInv B) by
    exact ⟨_,this.choose_spec.1⟩
  refine exists_joins _ ?_ ?_
  · intro i a hz
    have g := (hd ⟨i,a,hz⟩).2
    rw [h.anta_γ,h.anta_α] at g
    have g := g.map (jetInv B)
    rw [← RingHom.comp_apply,jetInv_unjet,← RingHom.comp_apply,jetInv_unjet] at g
    exact g
  · intro i a hz
    change Gauge.map (jetInv B) (d _).g = _
    rw [(hd _).1]
    exact congrArg (fun f => Gauge.map f ((⟨i,a,hz⟩ : r.Hot).pivot x))
      (jetInv_unjet (A := B))

omit [PerfectRing B R.p] in
lemma anta_chart (e : S.inputs B) {z : r.Hot}
    (hp : (z.burr (l := ⊤) (by simp) (core.proj R.p _ (o.peg z t))
        ((S.page ⊤).app x)).IsPrincipal) :
    ∃ u v, Exchange.Chart z.a.x z.a.y (o.anta z t e) (z.horn x) u v := by
  obtain ⟨u,hu⟩ := hp.principal
  have hs : center z.a.x z.a.y (o.anta z t e).t
      (Gauge.map WittVector.constantCoeff (z.horn x)) = Ideal.span {u} := by
    rw [z.horn_coeff]; exact hu
  have ht : (o.anta z t e).t ∈ Ideal.span {u} := by
    rw [← hs]
    exact Ideal.subset_span (Set.mem_insert ..)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ht
  exact ⟨_,_,hv,hs⟩

lemma Valid.near_tusk (solve : LocalSolve) (h : o.Valid) (k : o.Kindled t e)
    (p : PrimeSpectrum B) (ht : core.proj R.p _ t ∈ p.asIdeal)
    (reg : IsRegular (core.proj R.p _ t)) (z : r.Hot)
    (pin : (z.burr (l := ⊤) (by simp) (core.proj R.p _ (o.peg z t))
        ((S.page ⊤).app x)).IsPrincipal) :
    Near p fun {C} f =>
      PerfectRing C R.p →
      IsRegular (core.proj R.p _ (R.line.map f t)) →
      ∃ d, o.Tusk (R.line.map f t) (S.inputs.map f e) ((S.atlas ⊤).map f x) z d := by
  obtain ⟨u,v,hc⟩ := anta_chart e pin
  have hz : (o.anta z t e).t ∈ p.asIdeal := by
    rw [o.anta_t]
    exact p.asIdeal.pow_mem_of_mem ht _ (h.pos _ _ z.h)
  obtain ⟨a,ha,hs⟩ := solve z.a.rx z.a.ry (h.anta_good z k reg) hc p.asIdeal p.isPrime hz
  refine ⟨a,ha,?_⟩
  intro C f hu _ reg
  specialize hs f.hom.toRingHom hu
  rw [o.anta_map,z.horn_map] at hs
  obtain ⟨d,hd⟩ := hs (h.anta_good z (k.map f) reg)
  exact ⟨d,hd.left,hd.valid⟩

lemma Valid.near_solution (solve : LocalSolve) (h : o.Valid) (k : o.Kindled t e)
    (p : PrimeSpectrum B) (ht : core.proj R.p _ t ∈ p.asIdeal)
    (reg : IsRegular (core.proj R.p _ t))
    (pin : ∀ z : r.Hot, (z.burr (l := ⊤) (by simp) (core.proj R.p _ (o.peg z t))
        ((S.page ⊤).app x)).IsPrincipal) :
    Near p fun {C} f =>
      PerfectRing C R.p →
      IsRegular (core.proj R.p _ (R.line.map f t)) →
      ∃ y, r.Joins (A.T.nudge A.N 0 (R.line.map f t) (S.inputs.map f e))
        ((S.atlas ⊤).map f x) y := by
  refine (Near.all fun z => h.near_tusk solve k p ht reg z (pin z)).mono ?_
  intro C f hs hc hr
  exact h.solution (fun z => hs z hc hr)

end Spark

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
