module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Formation
public import OAI.NumberTheory.Langlands.GlobalAssembly.Square
public import OAI.NumberTheory.Langlands.CFT.DecompGal
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import OAI.NumberTheory.Langlands.LocalGalois
import OAI.NumberTheory.Langlands.GlobalDescent
import OAI.NumberTheory.Langlands.LocalAssembly.Result
import OAI.NumberTheory.Langlands.TraceNormProperties

/-!
# Relative classes in a local-global square
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands

open Langlands.CFT Langlands.WeilAtlas

open Langlands.LocalWeil

variable {F E : GObj} {a : Spot F} {b : Spot E} {f : GArrow F E}
  (s : Square a b f.toClosureHom)

theorem Square.fin : s.core.base.Finite :=
  RingHom.finite_of_continuous_local _ (Place.continuous_map _ _)

theorem Square.galois : s.core.base.IsGalois := Place.isGalois_map f.gal s.over

abbrev Square.proj : a.W →* (Place.map f.base s.over).Gal :=
  (s.core.res s.fin s.galois).comp (toGalois _).toMonoidHom

theorem Square.proj_eqn (x) :
    decompGal f.gal s.over (s.proj x) = f.q (a.gal x) := by
  have eq : b.loc.comp f.toClosureHom = s.core.comp a.loc := by rw [s.core_eq,s.eq]
  have e := f.res_galMap f.fin f.gal s.core s.fin s.galois a.loc b.loc eq (toGalois _ x)
  refine Eq.trans ?_ e.symm
  ext y
  apply b.loc.base.injective
  erw [f.gal.map_restrict,b.base,decompGal_apply]
  rfl

theorem Square.proj_one (x) : s.proj x = 1 ↔ x ∈ Set.range s.incl := by
  rw [← (decompGal_injective f.gal s.over).eq_iff,s.proj_eqn,map_one,f.one_iff,s.mem]

variable [LocalFormation]

theorem Square.relative :
    ∃ R : Relative s.proj (unitAct (Place.map f.base s.over)),
      R.cls = localFund (Place.map f.base s.over) ∧
      (∀ x, R.ψ (s.incl x) = classArith _ x) ∧
      (∀ x, R.trace x = Units.map (Place.map f.base s.over).toMonoidHom (classArith _ x)) := by
  have c : Continuous s.core.base := Place.continuous_map _ _
  have e : s.incl = map s.core c := by
    unfold Square.incl
    congr 1
    exact s.core_eq.symm
  rw [e]
  exact LocalAssembly.relative s.core c s.galois

theorem Square.power (x) (gen : Generates (f.q (a.gal x))) :
    ∃ y, s.incl y = x ^ f.base.degree ∧ b.cl y = IdeleClass.map f.base (a.cl x) := by
  let l := Place.map f.base s.over
  let d := decompGal f.gal s.over
  have inj := decompGal_injective f.gal s.over
  rw [← s.proj_eqn] at gen
  have surj : Function.Surjective d := by
    intro g
    obtain ⟨n,rfl⟩ := gen g
    exact ⟨_,map_pow d _ _⟩
  have gen' : Generates (s.proj x) := by
    intro g
    obtain ⟨n,hn⟩ := gen (d g)
    exact ⟨n,inj ((map_pow d _ _).trans hn)⟩
  obtain ⟨R,-,e,t⟩ := s.relative
  have : Finite l.Gal := s.fin.gal
  have card : f.base.degree = Nat.card l.Gal :=
    f.card.symm.trans (Nat.card_congr (.ofBijective d ⟨inj,surj⟩)).symm
  rw [card]
  obtain ⟨y,hy⟩ := (s.proj_one (x ^ Nat.card l.Gal)).mp (by rw [map_pow]; exact pow_card_eq_one')
  refine ⟨y,hy,?_⟩
  change IdeleClass.single b.v (classArith _ y) = IdeleClass.map _ (IdeleClass.single _ _)
  rw [← e,hy, ← R.trace_generator _ gen',t,IdeleClass.map_single,
    Fintype.prod_eq_single ⟨b.v,s.over⟩]
  · rfl
  rintro ⟨w,hw⟩ ne
  obtain ⟨g,hg⟩ := Place.gal_transitive f.gal (s.over.trans hw.symm)
  obtain ⟨z,rfl⟩ := surj g
  exact (ne (Subtype.ext (hg.symm.trans (restrict_decompGal f.gal s.over z)))).elim

end OAI.NumberTheory.Langlands.GlobalAssembly
