module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedTower
public import OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs

/-! # The opposed filtrations supplied by the mixed-complex lemma -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Deligne.WTower.Opposed

variable {C : WTower} {F G : Side C} (o : Opposed F G)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℤ} (e : V ≃+ C.tot n)
  {W P Q : ℤ → Submodule ℂ V}
  (hw : ∀ m x, x ∈ W m ↔ ∃ y, C.inc m n y = e x)
  (hp : ∀ p x, x ∈ P p ↔ ∃ y, (F.f p).tot n y = e x)

include hp

private lemma anti : Antitone P := by
  intro p q h x hx
  obtain ⟨y,hy⟩ := (hp _ _).mp hx
  obtain ⟨z,hz⟩ := F.anti_tot h n y
  exact (hp _ _).mpr ⟨z,hz.trans hy⟩

private lemma top : ∃ p, P p = ⊤ :=
  ⟨0,eq_top_iff.mpr fun x _ => (hp _ _).mpr ((F.full.tot n).2 (e x))⟩

include o

private lemma bot : ∃ p, P p = ⊥ := by
  obtain ⟨p,b⟩ := o.side_bot n
  refine ⟨p,eq_bot_iff.mpr fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := (hp _ _).mp hx
  exact e.injective (by rw [← hy,b.elim y 0,map_zero,map_zero])

include hw


private lemma lift (m p : ℤ) (x : V) (hx : x ∈ W (m-1) ⊔ (W m ⊓ P p)) :
    ∃ a y, C.inc m n (C.up m n a + (F.f p).W m n y) = e x := by
  obtain ⟨x,hxw,y,⟨yw,yp⟩,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,ha⟩ := (hw _ _).mp hxw
  obtain ⟨b,hb⟩ := (hw _ _).mp yw
  obtain ⟨c,hc⟩ := (hp _ _).mp yp
  obtain ⟨z,-,hz⟩ := o.strict _ _ _ _ _ (hc.trans hb.symm)
  exact ⟨a,z,by rw [hz,map_add,map_add,C.inc_up,ha,hb]⟩

omit o in
private lemma mem (m p : ℤ) (x) :
    e.symm (C.inc m n ((F.f p).W m n x)) ∈ W m ⊓ P p :=
  ⟨(hw _ _).mpr ⟨_, (e.apply_symm_apply _).symm⟩,
   (hp _ _).mpr ⟨_, by rw [e.apply_symm_apply,Hom.inc]⟩⟩

theorem isOpposed
    (hq : ∀ q x, x ∈ Q q ↔ ∃ y, (G.f q).tot n y = e x) :
    Groups.IsOpposed W P Q where
  antiF := anti e hp
  antiG := anti e hq
  topF := top e hp
  topG := top e hq
  botF := bot o e hp
  botG := bot o.swap e hq
  monoW := by
    refine monotone_int_of_le_succ fun k => ?_
    obtain ⟨m,rfl⟩ : ∃ m, k = m-1 := ⟨k+1,by omega⟩
    rw [sub_add_cancel]
    intro x hx
    obtain ⟨y,hy⟩ := (hw _ _).mp hx
    exact (hw _ _).mpr ⟨C.up m n y,(C.inc_up ..).trans hy⟩
  topW := by
    obtain ⟨m,b⟩ := (o.regular.eventual n).exists
    exact ⟨m,eq_top_iff.mpr fun x _ => (hw _ _).mpr (b.2 (e x))⟩
  botW := by
    refine ⟨-1,eq_bot_iff.mpr fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := (hw _ _).mp hx
    exact e.injective (by rw [← hy, (o.regular.bot _ (by decide) n).elim y 0, map_zero,map_zero])
  disjoint m p q s := by
    rintro x ⟨xf,xg⟩
    obtain ⟨a,u,hu⟩ := lift o e hw hp _ _ _ xf
    obtain ⟨b,v,hv⟩ := lift o.swap e hw hq _ _ _ xg
    obtain ⟨c,hc⟩ := o.disjoint m n p q (by omega) a b u v
      (o.degenerates.inc o.regular m n (hu.trans hv.symm))
    exact (hw _ _).mpr ⟨c,by rw [← C.inc_up,hc,hu]⟩
  spanning m p q s := by
    intro x hx
    obtain ⟨z,hz⟩ := (hw _ _).mp hx
    obtain ⟨a,u,v,rfl⟩ := o.spans m n p q s z
    rw [← e.symm_apply_apply x, ← hz, map_add, map_add (C.inc ..), C.inc_up,
      map_add, map_add]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,mem e hw hq _ _ v,rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨_,(hw _ _).mpr ⟨_,(e.apply_symm_apply _).symm⟩,_,mem e hw hp _ _ u,rfl⟩

end OAI.NumberTheory.Transcendence.Deligne.WTower.Opposed
