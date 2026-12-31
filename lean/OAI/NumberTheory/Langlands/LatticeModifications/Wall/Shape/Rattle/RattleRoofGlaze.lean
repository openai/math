module

public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode.Dyad
public import OAI.NumberTheory.Langlands.AG.VDivReal

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pitched

/-!
# The Burner meets the exchange criterion: Kindled implies pitched; clefts give principal centers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {o : r.Spark A} {f : Fuel o} (z : r.Hot)
  {B : R.Alg} {t : R.Coord B}

lemma Spark.Valid.pitched (ho : o.Valid) {e} (k : o.Kindled t e) (reg : IsRegular t) :
    r.Pitched z.h (A.T.nudge A.N 0 t e) (o.peg z t) :=
  ⟨o.peg_reg z _ reg, ⟨_,(ho.preLead_eq ..).symm⟩, ⟨_,(ho.postLead_eq ..).symm⟩,ho.assoc _ _ _ k⟩

lemma Fuel.Sound.glaze_val (hf : f.Sound)
    (s : f.M.space B) (eq : f.M.flexBase.app s = t)
    (x : S.atlas ⊤ B)
    (ex : (f.M.map.app s).2 = (S.forget le_top).app x) :
    (r.coreIdeal z.h (by simp) (o.peg z t) x).map (core.proj R.p _).hom =
      (f.coal z).u.ideal.val s := by
  rw [hf.ideal, ← eq]
  rw [← coreIdeal_forget _ z.h _ le_top (l := 1) zero_lt_one]
  change _ = z.burr zero_lt_one _ ((S.page 1).app (f.M.map.app s).2)
  rw [ex]
  exact z.burr_map ..

lemma Fuel.Sound.glaze [PerfectRing B R.p] (hf : f.Sound)
    (s : f.M.space B) (eq : f.M.flexBase.app s = t)
    (x : S.atlas ⊤ B) (ex : (f.M.map.app s).2 = (S.forget le_top).app x)
    {a b} (cleft : (f.coal z).Cleft s a b) :
    ∃ u v, core.proj R.p B u = a ∧ core.proj R.p B v = b ∧
      o.peg z t = u*v ∧ r.coreIdeal z.h (by simp) (o.peg z t) x = Ideal.span {u} := by
  let g := core.proj R.p B
  have bij := ConcreteCategory.bijective_of_isIso g
  obtain ⟨u,rfl⟩ := bij.surjective a
  obtain ⟨v,rfl⟩ := bij.surjective b
  refine ⟨_,_,rfl,rfl,bij.injective ?_,?_⟩
  · rw [← eq]
    exact (map_pow g.hom ..).trans (cleft.peg.trans ((map_mul g.hom ..).symm))
  have inv : Function.LeftInverse (Ideal.comap g.hom) (Ideal.map g.hom) :=
    fun _ => Ideal.comap_map_of_bijective g.hom bij
  apply inv.injective
  rw [Ideal.map_span,Set.image_singleton]
  exact (hf.glaze_val z s eq x ex).trans cleft.span

end Shape.Rattle

namespace Shape.Rattle.Fuel

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {o : r.Spark A} (f : Fuel o) (z : r.Hot) (m : z.a.Mode)

def pulp : EStamp f.M.gd := (f.coal z).ink m.dyad

lemma pulp_dab : f.pulp z .dab = (f.coal z).u := (f.coal z).ink_u

/-- The docket at integral tax. Proposed vertical jump sheet for a block.
Class, effectivity upon adding back the scalar, and
arbitrary valuation bound follow from the `Coal.net` lemmas. -/
def docket (tax : ℕ) : VDiv f.M.param :=
  (f.coal z).net m.dyad tax

lemma docket_class (tax : ℕ) : VDiv.cls (f.docket z m tax) = (f.pulp z m).L.dual.cls :=
  (f.coal z).net_cls _ _

/-- Real tax version. -/
def charge (tax : ℝ) : VDivR f.M.param :=
  RealCoeff.of ((f.coal z).post m.dyad) - tax • o.order z.i • VDivR.scalar _

lemma charge_nat (tax : ℕ) :
    f.charge z m tax = RealCoeff.of (f.docket z m tax) := by
  rw [charge,docket,Coal.net,Nat.cast_smul_eq_nsmul,map_sub,map_nsmul,map_nsmul]
  rfl

lemma charge_class (tax) :
    VDivR.cls (f.charge z m tax) = EPicR.cls (f.pulp z m).L.dual := by
  have g := f.docket_class z m 0
  rw [docket,Coal.net,zero_smul,sub_zero] at g
  simp [charge,g,EPicR.cls]

end Shape.Rattle.Fuel

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
