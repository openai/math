module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site.SealBasic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! Simultaneous cell attachment. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site

open CategoryTheory Limits Category

universe u

variable {C : Type u} [Category.{0} C] {T K : C} (s : Site T) (t : K ⟶ T)

@[expose] section

structure Request where
  i : s.I
  c : s.B i ⟶ T
  ok : s.ok i c
  a : s.A i ⟶ K
  h : a ≫ t = s.tile i ≫ c

variable [HasColimitsOfSize.{0,0} C]

def tub : (∐ fun r : Request s t => s.A r.i) ⟶ (∐ fun r : Request s t => s.B r.i) :=
  Sigma.desc fun r => s.tile r.i ≫ Sigma.ι (fun r : Request s t => s.B r.i) r

def wall : (∐ fun r : Request s t => s.A r.i) ⟶ K :=
  Sigma.desc fun r => r.a

abbrev thick := pushout (wall s t) (tub s t)
abbrev toThick : K ⟶ thick s t := pushout.inl ..

def edge (r : Request s t) : s.B r.i ⟶ thick s t :=
  Sigma.ι (fun r : Request s t => s.B r.i) r ≫ pushout.inr ..

def probe : thick s t ⟶ T :=
  pushout.desc t (Sigma.desc fun r => r.c) (by
    apply Sigma.hom_ext
    intro r
    rw [wall,tub,Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc_assoc, assoc,Sigma.ι_comp_desc]
    exact r.h)

theorem thick_probe : toThick s t ≫ probe s t = t := pushout.inl_desc ..

theorem edge_probe (r : Request s t) : edge s t r ≫ probe s t = r.c := by
  rw [edge,probe,assoc,pushout.inr_desc,Sigma.ι_comp_desc]

theorem tile_edge (r : Request s t) : s.tile r.i ≫ edge s t r = r.a ≫ toThick s t := by
  have e :=
    congrArg (Sigma.ι (fun r : Request s t => s.A r.i) r ≫ ·)
      (pushout.condition (f := wall s t) (g := tub s t))
  rw [←assoc,←assoc _ (tub ..)] at e
  have h₁ : Sigma.ι _ r ≫ wall s t = r.a := Sigma.ι_comp_desc _ _
  have h₂ : Sigma.ι _ r ≫ tub s t =
      s.tile r.i ≫ Sigma.ι (fun r : Request s t => s.B r.i) r := Sigma.ι_comp_desc _ _
  rw [h₁,h₂,assoc] at e
  exact e.symm

theorem saturates_thick : s.Saturates (toThick s t) (probe s t) := by
  intro i c hc a h
  rw [thick_probe] at h
  let r : Request s t := ⟨i,c,hc,a,h⟩
  exact ⟨edge s t r,tile_edge s t r,edge_probe s t r⟩


variable {Y : C} (d : Demand Y)

lemma coproduct {J : Type} (f : J → C) (a : ∀ i, d.obj (f i)) :
    ∃ u : d.obj (∐ f), ∀ i, d.pull (Sigma.ι f i) u = a i := by
  obtain ⟨u,h⟩ := d.glue (colimit.isColimit (Discrete.functor f))
    (fun i => a i.as) (by
      intro i j g
      obtain rfl : i = j := by ext; exact Discrete.eq_of_hom g
      rw [Subsingleton.elim g (𝟙 _), Functor.map_id]
      exact d.id _)
  exact ⟨u,fun i => h ⟨i⟩⟩

lemma coprod_ext {J : Type} (f : J → C) {u v : d.obj (∐ f)}
    (h : ∀ i, d.pull (Sigma.ι f i) u = d.pull (Sigma.ι f i) v) :
    u = v :=
  d.ext (colimit.isColimit (Discrete.functor f)) (fun i => h i.as)

lemma glue_span {S V W : C} (f : S ⟶ V) (g : S ⟶ W) {a b}
    (h : d.pull f a = d.pull g b) :
    ∃ u : d.obj (pushout f g), d.pull (pushout.inl _ _) u = a ∧ d.pull (pushout.inr _ _) u = b := by
  let e (i) : d.obj ((span f g).obj i) := by
    cases i
    · exact d.pull f a
    · rename_i j
      cases j
      · exact a
      · exact b
  have comp : ∀ i j (k : i ⟶ j), d.pull ((span f g).map k) (e j) = e i := by
    intro i j k
    cases k
    · change d.pull ((span f g).map (𝟙 _)) (e _) = e _
      rw [Functor.map_id,d.id]
    · rename_i j
      cases j
      · rfl
      · exact h.symm
  obtain ⟨u,p⟩ := d.glue (pushoutIsPushout f g) e comp
  exact ⟨u,p .left,p .right⟩


theorem built_thick : s.Built (toThick s t) (probe s t) := by
  intro Y p _ b hb a ha
  have fill (r : Request s t) :
      ∃ w, p.pull (s.tile r.i) w = p.pull r.a a ∧ p.p w = edge s t r ≫ b := by
    refine hb r.i (edge s t r) ?_ (p.pull r.a a) ?_
    · rw [edge_probe]; exact r.ok
    · rw [p.w,ha,← assoc,← assoc,tile_edge]
  choose w hw hwp using fill
  obtain ⟨v,hv⟩ := coproduct p _ w
  have h : p.pull (wall s t) a = p.pull (tub s t) v := by
    apply coprod_ext
    intro r
    rw [← p.comp,← p.comp,wall,tub,Sigma.ι_comp_desc,Sigma.ι_comp_desc,p.comp,hv,hw]
  obtain ⟨u,hu,hu'⟩ := glue_span p _ _ h
  refine ⟨u,hu,?_⟩
  apply pushout.hom_ext
  · rw [← p.w,hu]
    exact ha
  · rw [← p.w,hu']
    apply Sigma.hom_ext
    intro r
    rw [← p.w,hv,hwp,edge,assoc]

end

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site
