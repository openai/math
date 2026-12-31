module

public import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Schur
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Finite check toolkit (also with restricted coefficients) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A B C E : Ac.{0}} [Abel E] [Tensor E] [Measured E]
  {j : AF B E}

/-- Restricted target. -/
structure Sample (C B : Ac.{0}) where
  mass : C → ℝ
  law : TLaw C B

variable {L : Sample C B}

/-- Desired outcomes of checks. -/
def Sample.target (L : Sample C B) : Check C B → ℝ
  | .tail X => L.mass X
  | .head X => L.mass X
  | .identity X => L.mass X
  | .add _ _ => 0
  | @Check.comp _ _ _ Y _ _ _ => L.mass Y
  | .test t => L.law t

def Sample.Approx (L : Sample C B) (j : AF B E) : Prop :=
  L.target ∈ closure (Set.range fun P : BiChart C E => P.eval j)

def TLaw.sample [Tensor A] (l : TLaw C A) : Sample C A := ⟨l.mass, l⟩

theorem realizable_iff [Abel A] [Tensor A] [Measured A] (l : TLaw C A) :
    Realizable l ↔ l.sample.Approx (AF.id A) := by
  have e : l.target = l.sample.target := funext fun k => by cases k <;> rfl
  rw [Realizable, e]; rfl

structure BiChart.Iso (P Q : BiChart C B) where
  tail : ∀ X, IsoA (P.tail X) (Q.tail X)
  head : ∀ X, IsoA (P.head X) (Q.head X)
  sq : ∀ {X Y} (f : Mor X Y), P.arr f ≫ₐ (head Y).hom = (tail X).hom ≫ₐ Q.arr f

def BiChart.Iso.fmt {P Q : BiChart C B} (e : P.Iso Q) {ι : Type} (p : Fmt C ι) :
    (P.fmt p).Iso (Q.fmt p) :=
  ⟨e.tail _, e.head _, fun i => e.sq (p.arr i)⟩

theorem BiChart.diagram (P : BiChart C E) (h : P.eval j = L.target) :
    ∃ F : AF C E, (∀ X, len E (F X) = L.mass X) ∧ observe F j = L.law ∧
      Nonempty ((ofAF F).Iso P) := by
  have ht (X) : len E (P.tail X) = L.mass X := congrFun h (.tail X)
  have hu (X) : len E (P.head X) = L.mass X := congrFun h (.head X)
  have mk (X) : (P.arr (aid X)).IsIso := by
    have hi : (len E).rk (P.arr (aid X)) = L.mass X := congrFun h (.identity X)
    rw [(len_faithful E).isIso_iff, ht, hu, hi]; simp
  let e X := (mk X).iso
  have he X : P.arr (aid X) = (e X).hom := rfl
  let F : AF C E := {
    obj := P.tail
    map := fun {_ Y} f => P.arr f ≫ₐ (e Y).inv
    map_aid := fun _ => by rw [he]; simp
    map_add := fun f g => by
      have hh := congrFun h (.add f g)
      rw [eval, Sample.target, (len_faithful E).rk_eq_zero, sub_eq_zero] at hh
      rw [hh, Mor.add_seq]
    map_seq := fun f g => by
      have hh := congrFun h (.comp f g)
      rw [eval, Sample.target, he, ← ht, schur_iff] at hh
      simp [← hh] }
  let u : (ofAF F).Iso P := ⟨fun _ => .refl _, e, fun f => by
    change (P.arr f ≫ₐ (e _).inv) ≫ₐ (e _).hom = aid _ ≫ₐ P.arr f
    simp⟩
  refine ⟨F, ht, ?_, ⟨u⟩⟩
  refine funext fun t => Eq.trans ?_ (show _ = L.law t from congrFun h (.test t))
  exact (len E).respectsSplit.sq _ _
    (Fmt.pair_iso (tensorBi E) (u.fmt t.left) (.refl (t.right.map j)))


/-- Partial diagram on a domain. Objects and arrows may be junk outside it. -/
structure Sketch (L : Sample C B) (j : AF B E) where
  dom : Set C.Obj
  obj : C → E
  map : ∀ {X Y}, Mor X Y → Mor (obj X) (obj Y)
  aid_eq : ∀ {X}, X ∈ dom → map (aid X) = aid _
  add_eq : ∀ {X Y}, X ∈ dom → Y ∈ dom → ∀ f g : Mor X Y, map (f+g) = map f + map g
  seq_eq : ∀ {X Y Z}, X ∈ dom → Y ∈ dom → Z ∈ dom →
    ∀ (f : Mor X Y) (g : Mor Y Z), map (f ≫ₐ g) = map f ≫ₐ map g
  len_eq : ∀ {X}, X ∈ dom → len E (obj X) = L.mass X
  rk_eq : ∀ (t : Test C B), t.left.src ∈ dom → t.left.tgt ∈ dom →
    (len E).rk (Fmt.pair (tensorBi E) ⟨_,_,fun i => map (t.left.arr i)⟩ (t.right.map j))
      = L.law t

def sketchAll (F : AF C E) (h : observe F j = L.law) (hm : ∀ X, len E (F X) = L.mass X) :
    Sketch L j where
  dom := Set.univ
  obj := F.obj
  map := F.map
  aid_eq _ := F.map_aid _
  add_eq _ _ := F.map_add
  seq_eq _ _ _ := F.map_seq
  len_eq _ := hm _
  rk_eq t _ _ := congrFun h t

open Classical in
def Check.vertices : Check C B → Finset C.Obj
  | .tail X | .head X | .identity X => {X}
  | @Check.add _ _ X Y _ _ => {X,Y}
  | @Check.comp _ _ X Y Z _ _ => {X,Y,Z}
  | .test t => {t.left.src,t.left.tgt}

open Classical in
def Check.arrows : Check C B → Finset (Σ X Y : C, Mor X Y)
  | .tail _ | .head _ => ∅
  | .identity X => {⟨_,_,aid X⟩}
  | .add f g => {⟨_,_,f⟩,⟨_,_,g⟩,⟨_,_,f + g⟩}
  | @Check.comp _ _ _ Y _ f g =>
    {⟨_,_,f⟩,⟨_,_,g⟩,⟨_,_,f ≫ₐ g⟩,⟨_,_,aid Y⟩}
  | .test t => Finset.univ.image fun i => ⟨_,_,t.left.arr i⟩

theorem Sketch.eval (S : Sketch L j) (k : Check C B)
    (hs : ∀ X ∈ k.vertices, X ∈ S.dom)
    (T : C → E) (e : ∀ X, IsoA (T X) (S.obj X))
    (a : ∀ {X Y}, Mor X Y → Mor (T X) (S.obj Y))
    (ha : ∀ {X Y} (f : Mor X Y), (⟨_,_,f⟩ : Σ X Y : C, Mor X Y) ∈ k.arrows →
      a f = (e X).hom ≫ₐ S.map f) :
    BiChart.eval ⟨T,S.obj,a⟩ j k = L.target k := by
  classical
  cases k <;> simp only [BiChart.eval, Sample.target] <;> simp [Check.vertices] at hs
  case tail X => exact ((len E).iso (e X)).trans (S.len_eq hs)
  case head => exact S.len_eq hs
  case identity X =>
    rw [ha _ (by simp [Check.arrows]), S.aid_eq hs, Mor.seq_aid,
      (len E).rk_monic (e X).hom_monic, (len E).iso (e X), S.len_eq hs]
  case add X Y f g =>
    rw [ha (f+g) (by simp [Check.arrows]), ha f (by simp [Check.arrows]),
      ha g (by simp [Check.arrows]), S.add_eq hs.1 hs.2, Mor.seq_add, sub_self, Length.rk_zero]
  case comp X Y Z f g =>
    rw [ha (aid Y) (by simp [Check.arrows]), S.aid_eq hs.2.1, Mor.seq_aid,
      ← S.len_eq hs.2.1, ← (len E).iso (e Y), schur_iff,
      ha (f ≫ₐ g) (by simp [Check.arrows]), ha f (by simp [Check.arrows]),
      ha g (by simp [Check.arrows]), S.seq_eq hs.1 hs.2.1 hs.2.2]
    simp
  case test t =>
    rw [← S.rk_eq _ hs.1 hs.2]
    suffices h : Fmt.Iso (BiChart.fmt ⟨T,S.obj,a⟩ t.left) ⟨_,_,fun i => S.map (t.left.arr i)⟩ from
      (len E).respectsSplit.sq _ _ (Fmt.pair_iso (tensorBi E) h (.refl (t.right.map j)))
    refine ⟨e _,.refl _,?_⟩
    intro i
    change a _ ≫ₐ aid _ = _
    rw [Mor.seq_aid]
    exact ha _ (by simp only [Check.arrows]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))

end OAI.NumberTheory.Langlands.Law

