module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth

/-!
# Operations with cloth patches
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

namespace Row

variable {M C : Type} [SmallCategory C]

/-- A source map carries through an iso. -/
def Visa (r s : Row M C) (f : r.src ⟶ s.src) : Prop :=
  ∃ e : r ≅ s, e.hom.src = f

variable {r s t : Row M C} {f : r.src ⟶ s.src} {g : s.src ⟶ t.src}

lemma Visa.isIso (h : r.Visa s f) : IsIso f := by
  obtain ⟨e,rfl⟩ := h
  infer_instance

lemma Visa.comp (h : r.Visa s f) (k : s.Visa t g) : r.Visa t (f ≫ g) := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨e ≪≫ j, rfl⟩

lemma Visa.inv (h : r.Visa s f) (i : s.src ⟶ r.src) (hi : f ≫ i = 𝟙 _) :
    s.Visa r i := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi e.hom.src, hi]
  exact (srcIso e).hom_inv_id

lemma Visa.map (h : r.Visa s f) {D : Type} [SmallCategory D] (F : C ⥤ D) :
    (r.map F).Visa (s.map F) (F.map f) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨mapIso e F, rfl⟩

end Row


end OAI.NumberTheory.Langlands.LatticeModifications.Cache

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
open _root_.CategoryTheory Filter DG

variable {M : Type} {Z Z' : DGCat.{0}} {G J : Graph} {T : Type} [SmallCategory T]
variable {a b c : Cloth G T M Z} {l : Filter T}

@[refl]
lemma Equal.refl (a : Cloth G T M Z) : a.Equal a :=
  ⟨⟨fun _ _ => Iso.refl _, fun _ _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm,
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩

private theorem rev {r s r' s' : Row M Z.Obj} {f : r.src ⟶ s.src} {g : r'.src ⟶ s'.src}
    {e : r ≅ r'} {j : s ≅ s'} (h : f ≫ j.hom.src = e.hom.src ≫ g) :
    g ≫ j.inv.src = e.inv.src ≫ f :=
  (Row.srcIso j).comp_inv_eq.mpr <|
    Category.assoc .. |>.trans ((Row.srcIso e).inv_comp_eq.mpr h) |>.symm

@[symm]
lemma Equal.symm (p : a.Equal b) : b.Equal a := by
  obtain ⟨e⟩ := p
  exact ⟨⟨fun v x => (e.iso v x).symm,
    fun _ _ _ _ => rev (e.thread _ _), fun _ _ => rev (e.wire _ _)⟩⟩

private theorem pair {r s t r' s' t' : Z.Obj} {f : r ⟶ r'} {g : s ⟶ s'} {h : t ⟶ t'}
    {x : r ⟶ s} {y : s ⟶ t} {z : r' ⟶ s'} {w : s' ⟶ t'}

    (p : f ≫ z = x ≫ g) (q : g ≫ w = y ≫ h) :
    f ≫ z ≫ w = (x ≫ y) ≫ h := by
  rw [← Category.assoc, p, Category.assoc, q, ← Category.assoc]

lemma Equal.trans (p : a.Equal b) (q : b.Equal c) : a.Equal c := by
  obtain ⟨e⟩ := p
  obtain ⟨j⟩ := q
  exact ⟨⟨fun v x => e.iso v x ≪≫ j.iso v x,
    fun _ _ _ _ => pair (e.thread _ _) (j.thread _ _),
    fun _ _ => pair (e.wire _ _) (j.wire _ _)⟩⟩

lemma Equal.pre (p : a.Equal b) (u : J.Map G) : (a.pre u).Equal (b.pre u) := by
  obtain ⟨e⟩ := p
  exact ⟨⟨fun v => e.iso (u.obj v), fun _ => e.thread _, fun _ => e.wire _⟩⟩

private theorem send (F : Z.Obj ⥤ Z'.Obj) {r s t u : Z.Obj}
    {f : r ⟶ s} {g : s ⟶ u} {h : r ⟶ t} {k : t ⟶ u}
    (p : f ≫ g = h ≫ k) :
    F.map f ≫ F.map g = F.map h ≫ F.map k := by
  rw [← F.map_comp, p, F.map_comp]


lemma Equal.post (p : a.Equal b) (F : Z.Obj ⥤ Z'.Obj) : (a.post F).Equal (b.post F) := by
  obtain ⟨e⟩ := p
  exact ⟨⟨fun v x => Row.mapIso (e.iso v x) F,
    fun _ _ _ _ => send _ (e.thread _ _), fun _ _ => send _ (e.wire _ _)⟩⟩

abbrev Match (a b : Cloth G T M Z) (l : Filter T) : Prop := Nonempty (a.Patch b l)

lemma Equal.match (p : a.Equal b) (l : Filter T) : a.Match b l := by
  obtain ⟨e⟩ := p
  refine ⟨⟨fun _ _ => True, fun _ => Eventually.of_forall (fun _ => trivial),
    fun v x _ => e.iso v x, fun _ _ _ _ _ _ => e.thread _ _, fun _ => ?_⟩⟩
  exact Eventually.of_forall fun _ _ _ => e.wire _ _

@[symm]
lemma Match.symm (p : a.Match b l) : b.Match a l := by
  obtain ⟨e⟩ := p
  refine ⟨⟨_, e.high, fun v x h => (e.iso v x h).symm,
    fun _ _ _ _ h k => rev (e.thread _ _ h k), fun f => ?_⟩⟩
  exact (e.wire f).mono fun _ d h k => rev (d h k)


lemma Match.trans (p : a.Match b l) (q : b.Match c l) : a.Match c l := by
  obtain ⟨e⟩ := p
  obtain ⟨j⟩ := q
  exact ⟨⟨_, fun v => (e.high v).and (j.high v),
    fun v x h => e.iso v x h.1 ≪≫ j.iso v x h.2,
    fun _ _ _ _ h k => pair (e.thread _ _ h.1 k.1) (j.thread _ _ h.2 k.2),
    fun f => ((e.wire f).and (j.wire f)).mono fun _ d h k =>
      pair (d.1 h.1 k.1) (d.2 h.2 k.2)⟩⟩

lemma Match.pre (p : a.Match b l) (u : J.Map G) : (a.pre u).Match (b.pre u) l := by
  obtain ⟨e⟩ := p
  exact ⟨⟨fun v => e.ok (u.obj v), fun _ => e.high _, fun _ => e.iso _,
    fun _ => e.thread _, fun _ => e.wire _⟩⟩

lemma Match.post (p : a.Match b l) (F : Z.Obj ⥤ Z'.Obj) : (a.post F).Match (b.post F) l := by
  obtain ⟨e⟩ := p
  exact ⟨⟨_, e.high, fun _ _ h => Row.mapIso (e.iso _ _ h) F,
    fun _ _ _ _ h k => send F (e.thread _ _ h k),
    fun f => (e.wire f).mono fun _ d h k => send F (d h k)⟩⟩


lemma match_of {ok : G.Obj → T → Prop} (high : ∀ v, ∀ᶠ x in l, ok v x)
    (send : ∀ v x, ok v x → ((a.row v x).src ⟶ (b.row v x).src))
    (thread : ∀ v {x y} (f : x ⟶ y) h k,
      a.thread v f ≫ send v y k = send v x h ≫ b.thread v f)
    (wire : ∀ {v w} (e : G.edge v w), ∀ᶠ x in l, ∀ h k,
      a.wire e x ≫ send w x k = send v x h ≫ b.wire e x)
    (visa : ∀ v x h, (a.row v x).Visa (b.row v x) (send v x h)) :
    a.Match b l := by
  choose i di using visa
  refine ⟨⟨_, high, i, fun v _ _ f h k => ?_, fun e => ?_⟩⟩
  · rw [di, di]
    exact thread v f h k
  · filter_upwards [wire e] with x d h k
    rw [di, di]
    exact d h k

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cloth
