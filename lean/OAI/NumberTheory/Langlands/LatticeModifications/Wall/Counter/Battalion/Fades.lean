module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Extent
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Fuse

/-! # Eventual symbolic nullity on a support -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

variable {B : Battalion S σ} {i j k : B.I} [B.Rich] [Finite σ]

lemma fuse {d e c : (B.q i).E} (h : (B.q i).desk.Fuses d e c) :
    (B.q i).extent c = (B.q i).extent d ∩ (B.q i).extent e := by
  obtain ⟨a,b,rfl,rfl,g⟩ := h
  rw [(B.healthy i).extent_add,(B.healthy i).extent_add]
  rw [apart_iff (B.sees i), Set.disjoint_iff_inter_eq_empty] at g
  rw [← Set.union_inter_distrib_left,g,Set.union_empty]

lemma to_fuse (d e : (B.q i).E) :
    ∃ j, ∃ f : B.Move i j, ∃ c, (B.q j).desk.Fuses (f.depth d) (f.depth e) c := by
  obtain ⟨j,g,h,c,a,b,k,l,r,x,y,z⟩ := Rich.meets (B:=B) i
    ((B.q i).costs.eff d) ((B.q i).costs.eff e)
  let f : B.Move i j := ⟨g,h⟩
  have v := (B.healthy j).full
  obtain ⟨c,rfl⟩ := v.range_eCost k
  obtain ⟨a,rfl⟩ := v.range_eCost l
  obtain ⟨b,rfl⟩ := v.range_eCost r
  refine ⟨j,f,c,a,b,v.eCost_inj ?_,v.eCost_inj ?_,(apart_iff (B.sees j)).mpr z⟩
  · rw [f.eCost_depth,map_add]; exact x
  · rw [f.eCost_depth,map_add]; exact y


lemma later_fuse (d e : (B.q i).E) :
    Later i (fun j f => ∃ c, (B.q j).desk.Fuses (f.depth d) (f.depth e) c) := by
  intro j f
  obtain ⟨k,g,c,u⟩ := to_fuse (f.depth d) (f.depth e)
  refine ⟨k,g,?_⟩
  intro l h
  simp only [Move.comp_depth]
  exact ⟨_,u.map h.hom⟩

def Fades (i : B.I) (s : Region i) (x : (B.q i).desk.Poly) : Prop :=
  ∀ ⦃j⦄ (f : B.Move i j) (d), (B.q j).extent d ⊆ f.region s →
    Later j (fun k g => (B.q k).desk.ZeroOn [g.depth d] (g.poly (f.poly x)))

namespace Fades
variable {s t : Region i} {x y : (B.q i).desk.Poly}

lemma single (h : Fades i s x) {d} (u : (B.q i).extent d ⊆ s) :
    Later i (fun j f => (B.q j).desk.ZeroOn [f.depth d] (f.poly x)) := by
  simpa using h (.id i) d (by simpa)

lemma move (h : Fades i s x) (f : B.Move i j) :
    Fades j (f.region s) (f.poly x) := by
  intro k g d v
  simpa only [Move.comp_poly] using h (g.comp f) d (by rwa [Move.comp_region])

lemma mono (h : Fades i s x) (u : t ⊆ s) : Fades i t x :=
  fun _ f d v => h f d (v.trans (f.region_mono u))

lemma later (h : Later i (fun j f => Fades j (f.region s) (f.poly x))) :
    Fades i s x := by
  intro j f d v
  refine (h.move f).bind ?_
  intro k g u
  rw [Move.comp_region,Move.comp_poly] at u
  have r := u.single (d:=g.depth d) (by rw [g.extent_depth]; exact g.region_mono v)
  simpa only [Move.comp_depth, Move.comp_poly]

lemma dense (h : ∀ j (f : B.Move i j), ∃ k, ∃ g : B.Move j k,
    Fades k ((g.comp f).region s) ((g.comp f).poly x)) : Fades i s x := by
  apply later
  intro j f
  obtain ⟨k,g,u⟩ := h j f
  refine ⟨k,g,?_⟩
  intro l a
  rw [Move.comp_region,Move.comp_poly]; exact u.move a

lemma zero : Fades i s 0 := by
  intro j f d _
  exact .always (fun _ _ => by rw [map_zero,map_zero]; exact .zero _)

lemma add (h : Fades i s x) (k : Fades i s y) : Fades i s (x+y) := by
  intro j f d v
  refine ((h f d v).and (k f d v)).mono (fun _ _ u => ?_)
  rw [map_add,map_add]; exact u.1.add u.2

lemma mul (h : Fades i s x) (z) : Fades i s (z*x) := by
  intro j f d v
  refine (h f d v).mono (fun _ _ u => ?_)
  rw [map_mul,map_mul]; exact u.mul _

lemma empty : Fades i ∅ x := by
  intro j f d v
  have u : Dom d 0 := by rwa [dom,(B.healthy j).extent_zero]

  exact .always (fun _ g =>
    g.hom.zeroOn (r:=[d]) ((Desk.ZeroOn.empty _).mono (by simpa)))

lemma of_single {d} (h : (B.q i).desk.ZeroOn [d] x) :
    Fades i ((B.q i).extent d) x := by
  intro j f e v
  have u : Dom e (f.depth d) := by rwa [dom,f.extent_depth]
  exact .always (fun _ g =>
    g.hom.zeroOn (r:=[e]) ((f.hom.zeroOn h).mono (by simpa using u)))

lemma pair (h : Fades i s x) {d e}
    (v : (B.q i).extent d ∩ (B.q i).extent e ⊆ s) :
    Later i (fun j f => (B.q j).desk.ZeroOn [f.depth d,f.depth e] (f.poly x)) := by
  refine (later_fuse d e).bind ?_
  rintro j f ⟨c,k⟩
  have r := h f c (by
    rw [fuse k,f.extent_depth,f.extent_depth,← f.region_inter]
    exact f.region_mono v)
  refine r.mono fun _ g u => ?_
  rw [Move.comp_depth,Move.comp_depth,Move.comp_poly]
  exact (k.map g.hom).zeroOn u

lemma triple (h : Fades i s x) {d e c}
    (v : (B.q i).extent d ∩ (B.q i).extent e ∩ (B.q i).extent c ⊆ s) :
    Later i (fun j f => (B.q j).desk.ZeroOn [f.depth d,f.depth e,f.depth c] (f.poly x)) := by
  refine (later_fuse d e).bind ?_
  rintro j f ⟨a,k⟩
  have r := (h.move f).pair (d:=a) (e:=f.depth c) (by
    simp only [fuse k,Move.extent_depth,← Move.region_inter]
    exact f.region_mono v)
  refine r.mono fun _ g u => ?_
  simp only [Move.comp_depth,Move.comp_poly]
  exact (k.map g.hom).zeroOn u

lemma factor {d} (h : Fades i (s ∩ (B.q i).extent d) x) :
    Fades i s ((B.q i).desk.deriv ((B.q i).desk.v d) * x) := by
  intro j f e v
  have r := (h.move f).pair (d:=f.depth d) (e:=e) (by
    rw [f.region_inter,f.extent_depth]
    exact fun _ p => ⟨v p.2,p.1⟩)
  refine r.mono fun _ g u => ?_
  unfold Move.poly
  rw [map_mul,f.hom.poly_deriv,← f.hom.v,map_mul,g.hom.poly_deriv,← g.hom.v]
  exact .factor u

lemma union_extent {a b} (h : Fades i ((B.q i).extent a) x)
    (k : Fades i ((B.q i).extent b) x) :
    Fades i ((B.q i).extent a ∪ (B.q i).extent b) x := by
  intro j f d v
  rw [f.region_union,← f.extent_depth,← f.extent_depth] at v
  have r := h f (f.depth a) (by rw [f.extent_depth])
  have u := k f (f.depth b) (by rw [f.extent_depth])
  refine (r.and u).mono fun _ g w =>
    .cover (d:=g.depth (f.depth a)) (e:=g.depth (f.depth b))
      ?_ (w.1.larger (by simp)) (w.2.larger (by simp))
  exact ⟨_,List.mem_cons_self, by rw [← map_add]; exact g.hom.dom (dom_add v)⟩

lemma top (h : Fades i Set.univ x) :
    Later i (fun j f => (B.q j).desk.ZeroOn [(B.q j).desk.top] (f.poly x)) := by
  have r := h.single (d:=(B.q i).desk.top) (Set.subset_univ _)
  exact r.mono (fun _ f u => u.mono (by simpa using f.hom.top))

end Fades

def faded (i : B.I) (s : Region i) : Ideal (B.q i).desk.Poly where
  carrier := {x | Fades i s x}
  zero_mem' := .zero
  add_mem' := Fades.add
  smul_mem' z _ h := Fades.mul h z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
