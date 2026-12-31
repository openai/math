module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splice
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sound
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Semantic emitter calculus

Model reading lemmas, in particular the semantic meaning of lattice
meets. More generally, given f, `listen r s f` corresponds to the
sum of one reading group and the f-image of the other.

Uses finite API and emitter grade properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN ALab

variable {A C D : AL}

lemma quotient_split {G : Geo finiteKit} [EmCore G] (P : Em G (A.prod C)) :
    (grade (A := A.lab) (B := C.lab) P.state).1 = (P.quot (.split A C)).state := by
  rw [Em.state_quot, Flag.quot, Flag.split_coord, push_refl]

lemma ReadsOnly.reflect {X Y : Type*} {x : Ω → X} {e : X → Y} {S}
    (h : ReadsOnly S (fun i => e (x i))) (he : Function.Injective e) :
    ReadsOnly S x := by
  obtain ⟨_,f,g,d⟩ := h
  exact ⟨_,f,g,fun _ _ k => he (d k)⟩

namespace Model

variable {B : Bank} [FiniteAPI B.geo] {m : Model B}
  {r : Em B.geo A} {s : Em B.geo C} {x : Ω → A}

lemma read_pair {y : Ω → C} :
    m.Read (r.pair s) (fun ω => (x ω, y ω)) ↔ m.Read r x ∧ m.Read s y :=
  ⟨fun h => ⟨h.yields (h.cyl.map Prod.fst) (fun _ k => (sees_pair_iff.mp k).1),
    h.yields (h.cyl.map Prod.snd) (fun _ k => (sees_pair_iff.mp k).2)⟩,
    fun ⟨h,k⟩ => h.yields₂ k (h.cyl.map₂ k.cyl Prod.mk) (fun _ a b => sees_pair_iff.mpr ⟨a,b⟩)⟩

lemma read_rewire {e : C ≃+ A} :
    m.Read (rewire A e s) x ↔ m.Read s (fun ω => e.symm (x ω)) :=
  ⟨fun h => h.yields (h.cyl.map _) fun _ => (sees_rewire _ _ _ _ _).mp,
    fun h => h.yields (h.cyl.reflect e.symm.injective) fun _ => (sees_rewire _ _ _ _ _).mpr⟩

lemma read_splice {y : Ω → C} {f : C →+ A} :
    m.Read (splice r s f) (fun ω => (x ω,y ω)) ↔
      m.Read r (fun ω => x ω - f (y ω)) ∧ m.Read s y := by
  rw [splice,read_rewire]
  exact read_pair

variable [EmCore B.geo]

lemma read_sup {q : Em B.geo A} :
    m.Read (r ⊔ q) x ↔ m.Read r x ∧ m.Read q x :=
  ⟨fun h => ⟨h.mono le_sup_left,h.mono le_sup_right⟩,
    fun ⟨h,k⟩ => h.yields₂ k h.cyl fun _ i j => sees_sup_iff.mpr ⟨i,j⟩⟩

lemma Read.quot (h : m.Read r x) (f : Flag D A C) :
    m.Read (r.quot f) (fun ω => f.p (x ω)) :=
  h.comp f.p.addHom (r.emit_quot f)

lemma read_ker {f : Flag A C D} :
    m.Read (s.ker f) x ↔ m.Read s (fun ω => f.i (x ω)) :=
  ⟨fun h => h.comp f.i.addHom (s.ker_emit f),
    fun h => h.yields (h.cyl.reflect f.injective)
      (fun u => (s.emit_ker_iff (J := u.A.lab) f ⟨x ∘ u.draw,True.intro⟩ u.x).mpr)⟩

lemma read_both {y : Ω → C} {f : C →+ A} :
    m.Read (both r s f) y ↔ m.Read r (fun ω => f (y ω)) ∧ m.Read s y :=
  ⟨fun h => ⟨h.yields (h.cyl.map f) fun _ e => ((sees_both _ _ _ _ _).mp e).1,
    h.yields h.cyl fun _ e => ((sees_both _ _ _ _ _).mp e).2⟩,
    fun ⟨h,k⟩ => h.yields₂ k k.cyl fun _ i j => (sees_both _ _ _ _ _).mpr ⟨i,j⟩⟩

omit [FiniteAPI B.geo] in
lemma witnesses {I : Type*} [Nonempty I] {p : I → Em B.geo (A.prod C)}
    (hp : Directed (· ≤ ·) p)
    (h : ∀ i, m.Read ((p i).quot (.split A C)) x) :
    ∃ y : Ω → C, ∀ i, m.Read (p i) (fun ω => (x ω,y ω)) := by
  have hx := (h (Classical.arbitrary I)).cyl
  obtain ⟨y,hy,he⟩ := m.sat A C x hx (Set.range p) (Set.range_nonempty _)
    (directedOn_range.mpr hp) (by rintro _ ⟨i,rfl⟩; exact ⟨_, quotient_split _,(h i).2⟩)
  exact ⟨y,fun i => ⟨hx.pair hy, he _ ⟨i,rfl⟩⟩⟩

lemma splits {I : Type*} [Nonempty I]
    (r : I → Em B.geo A) (s : I → Em B.geo C) (f : C →+ A)
    (hp : Directed (· ≤ ·) (fun i => (r i,s i)))
    (h : ∀ i, m.Read (listen (r i) (s i) f) x) :
    ∃ y : Ω → C, ∀ i,
      m.Read (r i) (fun ω => x ω - f (y ω)) ∧ m.Read (s i) y := by
  obtain ⟨y,hy⟩ := witnesses (p := fun i => splice (r i) (s i) f)
    (fun i j => by
      obtain ⟨k,a,b⟩ := hp i j
      exact ⟨k,splice_mono f a.1 a.2, splice_mono f b.1 b.2⟩) h
  exact ⟨y,fun i => read_splice.mp (hy i)⟩

lemma read_listen {f : C →+ A} :
    m.Read (listen r s f) x ↔
      ∃ y : Ω → C, m.Read r (fun ω => x ω - f (y ω)) ∧ m.Read s y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := splits (fun _ : Unit => r) (fun _ => s) f
      (fun _ _ => ⟨(),le_rfl,le_rfl⟩) (fun _ => h)
    exact ⟨y,hy ()⟩
  · rintro ⟨y,h⟩
    exact (read_splice.mpr h).quot (.split A C)

lemma read_inf {q : Em B.geo A} :
    m.Read (r ⊓ q) x ↔
      ∃ y, m.Read r (fun ω => x ω - y ω) ∧ m.Read q y := by
  rw [← listen_id, read_listen]
  rfl

omit [EmCore B.geo] in
lemma Read.anchor_post [Control B.geo] {t}
    (h : m.Read (Em.c B.geo A t) x) (C : AL) (e : A → C) :
    m.Read (Em.c B.geo C t) (fun ω => e (x ω)) := by
  refine h.yields (h.cyl.map e) fun u hu => ?_
  have k : Low A ⟨x ∘ u.draw,True.intro⟩ u.x t := hu
  exact k.comp C ⟨e,True.intro⟩

lemma read_quot [Control B.geo] {f : Flag D C A} :
    m.Read (s.quot f) x ↔ ∃ y, m.Read s y ∧ ∀ ω, x ω = f.p (y ω) := by
  constructor
  · intro h
    obtain ⟨-,b,-,-,hs⟩ := s.bounded
    have e : listen (Em.c B.geo A b) s f.p.addHom ≤ s.quot f :=
      (Em.le_quot f).mpr ((le_listen _ _ _ _).mp le_rfl).2
    obtain ⟨y,a,h⟩ := read_listen.mp (h.mono e)
    refine ⟨_, ((a.anchor_post C f.σ).mono hs).add h, fun ω => ?_⟩
    rw [map_add, f.sec]
    exact (sub_add_cancel _ _).symm
  · rintro ⟨_,h,e⟩
    rw [funext e]
    exact h.quot f

end Model
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
