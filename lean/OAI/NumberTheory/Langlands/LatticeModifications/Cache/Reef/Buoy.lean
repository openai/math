module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.BUP.Moor

/-!
# Cash sparsely represented across the BUP

`Buoyed`: a solution of the following mooring problem for rows.
A “dry” row in a BUP category and given “wet” rows over a large set,
with a Moor for the source. Aim compatible Moor of target through
which each cash map is issued as a Haul seeing the wet maps on a
(payload-dependent) large set.

Here the variance including passage through a Ferry; also
uniqueness up to isomorphism of the dry Row for prescribed wet rows
and source Moor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open CategoryTheory DG BUP Filter

set_option autoImplicit false

variable {L : Type} {W : UFrame L} {C : L → DGCat.{0}} [∀ i, Stable (C i)]
variable {K : BUP W C}
variable {p q : L → Prop}

section edge

variable {x : ∀ i, p i → (C i).Obj} {y : ∀ i, q i → (C i).Obj}
    {X Y : K.cat.Obj}
variable (m : K.Moor p x X) (n : K.Moor q y Y)

/-- Restrict sparse representative to a smaller (still large) set. -/
def trim (l : ∀ᶠ i in W.f, q i) (g : ∀ i, q i → p i) :
    K.Moor q (fun i a => x i (g i a)) X :=
  ⟨l,m.keel,fun i a => m.wet i (g i a),m.dry⟩

variable {m n} {f : X ⟶ Y} (h : m.Haul n f)

def labelHaul {g : X ⟶ Y} (e : f = g) : m.Haul n g :=
  ⟨h.rod,by subst g; exact h.eq⟩
@[simp] theorem sees_label {g} (e : f = g) i a b :
    (labelHaul h e).sees i a b = h.sees i a b := rfl

end edge

section change

variable {x y : ∀ i, p i → (C i).Obj} {X Y : K.cat.Obj}
    (m : K.Moor p x X)
    (e : X ≅ Y) (w : ∀ i a, x i a ≅ y i a)

theorem remoored :
    ∃ (n : K.Moor p y Y) (h : m.Haul n e.hom), ∀ i a, h.sees i a a = (w i a).hom := by
  let n : K.Moor p y Y :=
    ⟨m.large,m.keel,fun i a => m.wet i a ≪≫ w i a,m.dry ≪≫ e⟩
  let h : m.Haul n e.hom :=
    ⟨𝟙 m.keel,by rw [K.q.h.map_id]; exact Category.id_comp (m.dry.hom ≫ e.hom)⟩
  refine ⟨n,h,fun i a => ?_⟩
  rw [← cancel_epi (m.wet i a).hom, ← h.sq]
  change (K.eval i).h.map (𝟙 _) ≫ _ = _
  rw [(K.eval i).h.map_id]
  exact Category.id_comp ((m.wet i a).hom ≫ (w i a).hom)

end change

variable {M : Type} (r : Row M K.cat.Obj)
    (rs : ∀ i, p i → Row M (C i).Obj)

def Buoyed (m : K.Moor p (fun i a => (rs i a).src) r.src) : Prop :=
  ∃ n : K.Moor p (fun i a => (rs i a).tgt) r.tgt,
    ∀ μ, ∃ h : m.Haul n (r.cash μ), ∀ᶠ i in W.f, ∀ a, h.sees i a a = (rs i a).cash μ

variable {r rs} {m : K.Moor p (fun i a => (rs i a).src) r.src}

lemma Buoyed.restrict (b : Buoyed r rs m)
    (l : ∀ᶠ i in W.f, q i) (g : ∀ i, q i → p i) :
    Buoyed r (fun i a => rs i (g i a)) (trim m l g) := by
  obtain ⟨n,h⟩ := b
  refine ⟨trim n l g, fun μ => ?_⟩
  obtain ⟨t,ht⟩ := h μ
  exact ⟨⟨t.rod,t.eq⟩,ht.mono fun i u a => u (g i a)⟩

lemma Buoyed.sail (b : Buoyed r rs m)
    {D : L → DGCat.{0}} [∀ i, Stable (D i)] {K' : BUP W D}
    {F : ∀ i, (C i).Obj ⥤ (D i).Obj} {G : K.cat.Obj ⥤ K'.cat.Obj}
    (a : K.Ferry K' F G) :
    Buoyed (r.map G) (fun i h => (rs i h).map (F i)) (a.sail m) := by
  obtain ⟨n,h⟩ := b
  refine ⟨a.sail n, fun μ => ?_⟩
  obtain ⟨t,ht⟩ := h μ
  exact ⟨a.carry t,ht.mono fun i u v =>
    (a.sees_carry ..).trans (congrArg (F i).map (u v))⟩

private theorem cash_seq {D : Type} [SmallCategory D]
    {r r' : Row M D} (e : r ≅ r') (μ : M) :
    e.hom.src ≫ r'.cash μ ≫ e.inv.tgt = r.cash μ := by
  rw [← Category.assoc, ← e.hom.comm, Category.assoc]
  exact (Row.tgtIso e).hom_inv_id ▸ Category.comp_id _

lemma Buoyed.pull
    {r' : Row M K.cat.Obj} {rs' : ∀ i, p i → Row M (C i).Obj}
    {m' : K.Moor p (fun i a => (rs' i a).src) r'.src}
    (b' : Buoyed r' rs' m')
    (e : r ≅ r') (w : ∀ i a, rs i a ≅ rs' i a)
    (t : m.Haul m' e.hom.src) (ht : ∀ᶠ i in W.f, ∀ a, t.sees i a a = (w i a).hom.src) :
    Buoyed r rs m := by
  obtain ⟨n',h⟩ := b'
  obtain ⟨n,j,jw⟩ := remoored n' (Row.tgtIso e.symm)
    (y := fun i a => (rs i a).tgt) (fun i a => Row.tgtIso (w i a).symm)
  refine ⟨n, fun μ => ?_⟩
  obtain ⟨c,hc⟩ := h μ
  refine ⟨labelHaul (t.seq (c.seq j)) (cash_seq e μ), ?_⟩
  filter_upwards [ht,hc] with i u v a
  erw [sees_label,t.sees_seq _ i a a a,c.sees_seq _ i a a a,v,jw,u]
  exact cash_seq (w i a) μ

lemma Buoyed.compare
    {r' : Row M K.cat.Obj} {rs' : ∀ i, q i → Row M (C i).Obj}
    {m' : K.Moor q (fun i a => (rs' i a).src) r'.src}
    (b : Buoyed r rs m) (b' : Buoyed r' rs' m') (k : K.Afloat)
    {d : L → Prop} (l : ∀ᶠ i in W.f, d i) (w : ∀ i, d i → ∀ a c, rs i a ≅ rs' i c)
    (e : r.src ≅ r'.src)
    (t : m.Haul m' e.hom)
    (ht : ∀ᶠ i in W.f, ∀ s a c, t.sees i a c = (w i s a c).hom.src) :
    ∃ f : r ≅ r', f.hom.src = e.hom := by
  obtain ⟨n,h⟩ := b
  obtain ⟨n',h'⟩ := b'
  obtain ⟨j,u,hu⟩ := n.iso n' k l (fun i s a c => Row.tgtIso (w i s a c))
  refine ⟨Row.isoMk e j (fun μ => ?_),rfl⟩
  obtain ⟨g,hg⟩ := h μ
  obtain ⟨g',hg'⟩ := h' μ
  apply g.detect_sq u t g' k
  filter_upwards [l,hg,hg',ht] with i s v v' z a _ c _
  rw [v,v',z s,hu i s]
  exact (w i s a c).hom.comm μ

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
