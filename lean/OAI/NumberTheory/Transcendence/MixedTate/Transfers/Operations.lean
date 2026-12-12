module

public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-!
# Operations on effective correspondences

Addition, graph, pre- and post-composition with maps, composition.
All given on geometric points; we verify closure.

Also: a single splitting cover can be chosen when the source is irreducible.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

variable {k : Type} [Field k]
variable {S T X Y Z : SchFT k}

lemma GP.exists_lift {f : X ⟶ Z} {g : Y ⟶ Z} {p : T ⟶ X} {q : T ⟶ Y}
    (h : IsPullback p.hom q.hom f.hom g.hom)
    (x : GP X) (y : GP Y) (e : f.pt x = g.pt y) :
    ∃ t : GP T, p.pt t = x ∧ q.pt t = y := by
  have e' : f.hom.pt x.val = g.hom.pt y.val := congrArg Subtype.val e
  exact ⟨⟨h.ptLift _ _ e', by rw [← p.pt_over, h.ptLift_fst]; exact x.prop⟩,
    Subtype.ext (h.ptLift_fst _ _ e'), Subtype.ext (h.ptLift_snd _ _ e')⟩

lemma Cycle.exists_split (c : Cycle S X) [IrreducibleSpace S.X] :
    ∃ (T : SchFT k) (p : T ⟶ S),
      IsFinite p.hom ∧ Surjective p.hom ∧
      ∃ fs : Multiset (T ⟶ X), ∀ t : GP T, c (p.pt t) = fs.map (·.pt t) := by
  obtain ⟨s, hs⟩ := GP.support_surjective S (genericPoint S.X)
  obtain ⟨T, p, hp, ⟨t, rfl⟩, h⟩ := c.isCycle s
  refine ⟨T, p, hp, ⟨fun x => ?_⟩, h⟩
  exact (genericPoint_specializes x).mem_closed
    p.hom.isClosedMap.isClosed_range ⟨t.val.support, hs⟩

namespace IsCycle

variable {c d : GP S → Multiset (GP X)}

lemma congr (hc : IsCycle c) (h : ∀ s, d s = c s) : IsCycle d :=
  funext h ▸ hc

lemma of_cover
    (h : ∀ s : GP S, ∃ (T : SchFT k) (p : T ⟶ S),
      IsFinite p.hom ∧ s ∈ Set.range p.pt ∧ IsCycle (fun t => c (p.pt t))) :
    IsCycle c := by
  intro s
  obtain ⟨T, p, hp, ⟨t, rfl⟩, h⟩ := h s
  obtain ⟨U, q, hq, ⟨u, rfl⟩, fs, h⟩ := h t
  exact ⟨U, q ≫ p, by rw [SFT.comp_hom]; infer_instance, ⟨u, SFT.pt_comp ..⟩,
    fs, fun _ => by rw [SFT.pt_comp]; apply h⟩

open Limits in
lemma pre (hc : IsCycle c) (f : T ⟶ S) : IsCycle (fun t => c (f.pt t)) := by
  intro t
  obtain ⟨U, p, hp, ⟨u, hu⟩, fs, h⟩ := hc (f.pt t)
  have sq := SFT.pullback_hom p f
  obtain ⟨v, -, hv⟩ := GP.exists_lift sq u t hu
  refine ⟨_, pullback.snd p f, MorphismProperty.of_isPullback sq hp,
    ⟨v, hv⟩, fs.map (pullback.fst p f ≫ ·), fun w => ?_⟩
  beta_reduce
  rw [← SFT.pt_comp, ← pullback.condition, SFT.pt_comp, h]
  simp [Multiset.map_map]

lemma post (hc : IsCycle c) (f : X ⟶ Y) :
    IsCycle (fun s => (c s).map f.pt) := by
  intro s
  obtain ⟨T, p, hp, hs, fs, h⟩ := hc s
  exact ⟨T, p, hp, hs, fs.map (· ≫ f),
    fun _ => by simp [h, Multiset.map_map]⟩

lemma tuple (fs : Multiset (S ⟶ X)) :
    IsCycle (fun s => fs.map (·.pt s)) :=
  fun s => ⟨_, 𝟙 S, by rw [SFT.id_hom]; infer_instance,
    ⟨s, SFT.pt_id _⟩, fs, by simp⟩

lemma graph (f : S ⟶ X) : IsCycle (fun s => {f.pt s}) := by
  simpa using tuple {f}

lemma zero : IsCycle (fun _ : GP S => (0 : Multiset (GP X))) := by
  simpa using tuple (0 : Multiset (S ⟶ X))

lemma add (hc : IsCycle c) (hd : IsCycle d) : IsCycle (fun s => c s + d s) := by
  apply of_cover
  intro s
  obtain ⟨T, p, hp, hs, fs, h⟩ := hc s
  refine ⟨T, p, hp, hs, ?_⟩
  intro t
  obtain ⟨U, q, hq, ht, gs, h'⟩ := hd.pre p t
  beta_reduce at h'
  exact ⟨U, q, hq, ht, fs.map (q ≫ ·) + gs,
    fun u => by simp [h, h', Multiset.map_map]⟩

lemma comp {e : GP X → Multiset (GP Y)} (hc : IsCycle c) (he : IsCycle e) :
    IsCycle (fun s => (c s).bind e) := by
  apply of_cover
  intro s
  obtain ⟨T, p, hp, hs, fs, h⟩ := hc s
  refine ⟨T, p, hp, hs, ?_⟩
  simp only [h]
  clear h
  induction fs using Multiset.induction with
  | empty => simpa using (zero (S := T) (X := Y))
  | cons f fs ih =>
    simpa [Multiset.cons_bind] using (he.pre f).add ih

end IsCycle

namespace Cycle

instance : Zero (Cycle S X) := ⟨⟨_, IsCycle.zero⟩⟩
instance : Add (Cycle S X) := ⟨fun c d => ⟨_, c.isCycle.add d.isCycle⟩⟩

@[simp] lemma zero_apply (s : GP S) : (0 : Cycle S X) s = 0 := rfl
@[simp] lemma add_apply (c d : Cycle S X) (s : GP S) : (c + d) s = c s + d s := rfl

instance : AddCommMonoid (Cycle S X) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _
  nsmul := nsmulRec

def eval (s : GP S) : Cycle S X →+ Multiset (GP X) where
  toFun c := c s
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply (s : GP S) (c : Cycle S X) : eval s c = c s := rfl

@[simp] lemma nsmul_apply (n : ℕ) (c : Cycle S X) (s : GP S) :
    (n • c) s = n • c s := map_nsmul (eval s) n c

@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (c : ι → Cycle S X) (s : GP S) :
    (∑ i ∈ t, c i) s = ∑ i ∈ t, c i s :=
  map_sum (eval s) c t

/-- Single-valued correspondence. -/
def graph (f : S ⟶ X) : Cycle S X := ⟨_, IsCycle.graph f⟩

@[simp] lemma graph_apply (f : S ⟶ X) (s : GP S) :
    graph f s = {f.pt s} := rfl

lemma graph_injective [IsReduced S.X] :
    Function.Injective (graph : (S ⟶ X) → _) := by
  intro _ _ h
  exact SFT.Hom.ext_geom (bigPt k) fun s => by simpa using DFunLike.congr_fun h s

def pre (f : T ⟶ S) : Cycle S X →+ Cycle T X where
  toFun c := ⟨_, c.isCycle.pre f⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pre_apply (f : T ⟶ S) (c : Cycle S X) (t : GP T) :
    pre f c t = c (f.pt t) := rfl

def post (f : X ⟶ Y) : Cycle S X →+ Cycle S Y where
  toFun c := ⟨_, c.isCycle.post f⟩
  map_zero' := rfl
  map_add' _ _ := ext fun _ => Multiset.map_add _ _ _

@[simp] lemma post_apply (f : X ⟶ Y) (c : Cycle S X) (s : GP S) :
    post f c s = (c s).map f.pt := rfl

@[simp] lemma pre_id (c : Cycle S X) : pre (𝟙 S) c = c :=
  ext fun _ => by simp

@[simp] lemma post_id (c : Cycle S X) : post (𝟙 X) c = c :=
  ext fun s => by
    rw [post_apply, show (𝟙 X : X ⟶ X).pt = (id : GP X → _) from
      funext (SFT.pt_id ·), Multiset.map_id]

lemma pre_comp {U : SchFT k} (f : U ⟶ T) (g : T ⟶ S) (c : Cycle S X) :
    pre (f ≫ g) c = pre f (pre g c) := ext fun _ => by simp

lemma post_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : Cycle S X) :
    post (f ≫ g) c = post g (post f c) :=
  ext fun _ => by
    rw [post_apply, post_apply, post_apply, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ => SFT.pt_comp ..

lemma pre_graph (f : T ⟶ S) (g : S ⟶ X) :
    pre f (graph g) = graph (f ≫ g) := ext fun _ => by simp

lemma post_graph (f : S ⟶ X) (g : X ⟶ Y) :
    post g (graph f) = graph (f ≫ g) := ext fun _ => by simp

lemma pre_post (f : T ⟶ S) (g : X ⟶ Y) (c : Cycle S X) :
    pre f (post g c) = post g (pre f c) := rfl

/-- Composition, in diagrammatic order. -/
def comp (c : Cycle S X) (d : Cycle X Y) : Cycle S Y :=
  ⟨_, c.isCycle.comp d.isCycle⟩

@[simp] lemma comp_apply (c : Cycle S X) (d : Cycle X Y) (s : GP S) :
    c.comp d s = (c s).bind d := rfl

lemma add_comp (c c' : Cycle S X) (d : Cycle X Y) :
    (c + c').comp d = c.comp d + c'.comp d :=
  ext fun _ => Multiset.add_bind _ _ _

lemma comp_add (c : Cycle S X) (d d' : Cycle X Y) :
    c.comp (d + d') = c.comp d + c.comp d' :=
  ext fun s => Multiset.bind_add (c s) d d'

@[simp] lemma zero_comp (d : Cycle X Y) :
    (0 : Cycle S X).comp d = 0 := ext fun _ => by simp

@[simp] lemma comp_zero (c : Cycle S X) :
    c.comp (0 : Cycle X Y) = 0 :=
  ext fun s => Multiset.bind_zero (c s)

lemma assoc (c : Cycle S X) (d : Cycle X Y) (e : Cycle Y Z) :
    (c.comp d).comp e = c.comp (d.comp e) :=
  ext fun _ => Multiset.bind_assoc

lemma graph_comp (f : T ⟶ S) (c : Cycle S X) :
    (graph f).comp c = pre f c :=
  ext fun _ => by simp

lemma comp_graph (c : Cycle S X) (f : X ⟶ Y) :
    c.comp (graph f) = post f c :=
  ext fun s => Multiset.bind_singleton (c s) f.pt

end Cycle
end OAI.NumberTheory.Transcendence.MixedTate.Transfers
