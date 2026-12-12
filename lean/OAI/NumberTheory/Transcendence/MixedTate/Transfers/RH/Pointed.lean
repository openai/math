module

public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH.Presheaf
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Homotopy

/-!
## Pointed codes

Labels with a class of "bad" labels set to zero; linearized presheaf.
A morphism is an equivalence if it's étale-locally bijective away
from the bad loci.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH

open DAK

variable {k : Type} [Field k]

variable {S T : SmFT k}

namespace Ab.Part
variable {A : Ab k}

def Near (P : A.Part) (x : A.obj S) : Prop :=
  ∀ s : S.X, ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
    A.res i x ∈ P.fiber T

lemma near (P : A.Part) {x} (hx : x ∈ P.fiber S) : P.Near x :=
  fun s => ⟨S,𝟙 _,inferInstanceAs (Etale (𝟙 _)),⟨s,rfl⟩,P.closed _ hx⟩

def sat (P : A.Part) : A.Part where
  fiber S := {
    carrier := {x | ∀ {T} (i : T ⟶ S), P.Near (A.res i x)}
    zero_mem' := by intro T i; rw [map_zero]; exact P.near (zero_mem _)
    neg_mem' := by
      intro x hx T i t
      obtain ⟨U,j,e,a,b⟩ := hx i t
      exact ⟨U,j,e,a, by rw [map_neg,map_neg]; exact neg_mem b⟩
    add_mem' := by
      intro x y hx hy T i t
      obtain ⟨U,j,e,⟨u,rfl⟩,a⟩ := hx i t
      obtain ⟨V,g,eg,⟨v,rfl⟩,b⟩ := hy (j ≫ i) u
      refine ⟨V,g ≫ j,inferInstanceAs (Etale (g.base.hom ≫ j.base.hom)),⟨v,rfl⟩,?_⟩
      rw [map_add,map_add,A.comp,A.comp, ← A.comp j i y]
      exact add_mem (P.closed g a) b
  }
  closed i _ hx _ j := by rw [← A.comp]; exact hx (j ≫ i)

lemma near_sat (P : A.Part) {x} (hx : x ∈ P.sat.fiber S) : P.Near x := by
  rw [← A.unit x]; exact hx _

instance : Bot A.Part := ⟨{
  fiber _ := ⊥
  closed i _ hx := by rw [AddSubgroup.mem_bot] at *; rw [hx,map_zero]
}⟩

end Ab.Part

structure Code (k : Type) [Field k] where
  Lab (S : SmFT k) : Type
  res {T S : SmFT k} (i : T ⟶ S) : Lab S → Lab T
  bad {S : SmFT k} (x : Lab S) : Prop
  unit {S : SmFT k} (x : Lab S) : res (𝟙 S) x = x
  comp {U T S : SmFT k} (i : U ⟶ T) (j : T ⟶ S) (x : Lab S) :
    res (i ≫ j) x = res i (res j x)
  closed {T S : SmFT k} (i : T ⟶ S) {x} : bad x → bad (res i x)

namespace Code
open scoped Classical
variable (C : Code k)

abbrev Good (S) := {x : C.Lab S // ¬ C.bad x}
abbrev Span (S) := C.Good S →₀ ℤ

def v (x : C.Lab S) : C.Span S :=
  if h : C.bad x then 0 else Finsupp.single ⟨x,h⟩ 1

lemma v_bad {x : C.Lab S} (h : C.bad x) : C.v x = 0 := dite_eq_left h

lemma v_good (x : C.Good S) : C.v x.1 = Finsupp.single x 1 := dite_eq_right x.2

lemma single (x : C.Good S) (z : ℤ) : Finsupp.single x z = z • C.v x.1 := by
  simp [C.v_good]

variable {M : Type*} [AddCommGroup M]

lemma hom_ext (f g : C.Span S →+ M) (h : ∀ x, f (C.v x) = g (C.v x)) : f = g :=
  Finsupp.addHom_ext fun x z => by rw [C.single,map_zsmul,map_zsmul,h]

def extend (f : C.Lab S → M) : C.Span S →+ M :=
  (Finsupp.linearCombination ℤ (fun x => f x.val)).toAddMonoidHom

lemma extend_v (f : C.Lab S → M) (h : ∀ x, C.bad x → f x = 0) (x) :
    C.extend f (C.v x) = f x := by
  unfold v
  split
  · rw [map_zero,h _ ‹_›]
  · simp [extend]

lemma mem_of_span (P : AddSubgroup (C.Span S)) (h : ∀ x, C.v x ∈ P) (z) : z ∈ P := by
  induction z using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add a b z _ _ ih =>
    rw [C.single]
    exact add_mem (zsmul_mem (h _) _) ih

def pull (i : T ⟶ S) : C.Span S →+ C.Span T := C.extend (fun x => C.v (C.res i x))

lemma pull_v (i : T ⟶ S) (x) : C.pull i (C.v x) = C.v (C.res i x) :=
  C.extend_v _ (fun _ hx => C.v_bad (C.closed i hx)) _

@[implicit_reducible]
def lin : Ab k where
  obj S := C.Span S
  res := C.pull
  unit x := DFunLike.congr_fun (C.hom_ext (C.pull _) (AddMonoidHom.id _)
    (fun z => by rw [C.pull_v,C.unit];rfl)) x
  comp i j x := DFunLike.congr_fun (C.hom_ext _ ((C.pull i).comp (C.pull j))
    (fun z => by rw [AddMonoidHom.comp_apply,C.pull_v,C.pull_v,C.pull_v,C.comp])) x

def desc (B : Ab k) (f : ∀ S, C.Lab S → B.obj S) (h : ∀ S x, C.bad x → f S x = 0)
    (hn : ∀ {T S} (i : T ⟶ S) x, f T (C.res i x) = B.res i (f S x)) :
    C.lin.Hom B where
  app S := C.extend (f S)
  natural {T S} i x :=
    DFunLike.congr_fun (C.hom_ext ((C.extend _).comp (C.pull i))
      ((B.res i).comp (C.extend _)) (fun y => by
        rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,C.pull_v,
          C.extend_v _ (h T),C.extend_v _ (h S),hn])) x

lemma desc_v (B : Ab k) (f h hn) (x : C.Lab S) :
    (C.desc B f h hn).app S (C.v x) = f S x := C.extend_v _ (h S) x

lemma dense (P : C.lin.Part)
    (h : ∀ S x, P.Near (C.v (S := S) x)) (z : C.Span S) : P.Near z :=
  P.near_sat (C.mem_of_span (P.sat.fiber S) (fun x _ i => by
    change P.Near (C.pull i _)
    rw [C.pull_v]
    exact h _ _) z)

/-! ## Maps on labels -/

structure Arrow (C D : Code k) where
  send {S : SmFT k} (x : C.Lab S) : D.Lab S
  bad {S : SmFT k} {x : C.Lab S} : C.bad x → D.bad (send x)
  natural {T S : SmFT k} (i : T ⟶ S) (x) : send (C.res i x) = D.res i (send x)

namespace Arrow
variable {C D : Code k} (F : C.Arrow D)

def map : C.lin.Hom D.lin :=
  C.desc _ (fun _ x => D.v (F.send x)) (fun _ _ hx => D.v_bad (F.bad hx))
    (fun i x => by rw [F.natural,← D.pull_v]; rfl)

lemma map_v (x : C.Lab S) : F.map.app S (C.v x) = D.v (F.send x) :=
  C.desc_v ..

/-- Bad-label and collision tests for local injectivity. -/
lemma ker_local
    (kill : ∀ (S : SmFT k) (s : S.X) x, D.bad (F.send x) →
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        C.bad (C.res i x))
    (sep : ∀ (S : SmFT k) (s : S.X) x y, F.send x = F.send y →
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        C.res i x = C.res i y ∨ C.bad (C.res i x) ∧ C.bad (C.res i y))
    (z : C.Span S) (hz : F.map.app S z = 0) :
    (⊥ : C.lin.Part).Near z := by
  let P := (⊥ : C.lin.Part)
  let q := P.sat.π.app S
  let g (y : D.Lab S) := if D.bad y then 0 else
    if h : ∃ x, F.send x = y then q (C.v h.choose) else 0
  have w : q = (D.extend g).comp (F.map.app S) := by
    refine C.hom_ext _ _ fun x => ?_
    rw [AddMonoidHom.comp_apply,F.map_v,D.extend_v _ (fun _ hb => ite_eq_left hb)]
    split
    · rename_i b
      apply (P.sat.π_eq_zero _).mpr
      intro T i t
      obtain ⟨U,j,a,e,h⟩ := kill T t (C.res i x) (by rw [F.natural]; exact D.closed i b)
      refine ⟨U,j,a,e,?_⟩
      change C.pull j (C.pull i _) = 0
      rw [C.pull_v,C.pull_v,C.v_bad h]
    · have b : ∃ y, F.send y = F.send x := ⟨_,rfl⟩
      rw [dite_eq_left b,← sub_eq_zero, ← map_sub]
      apply (P.sat.π_eq_zero _).mpr
      intro T i t
      obtain ⟨U,j,a,e,h⟩ := sep T t (C.res i x) (C.res i b.choose)
        (by rw [F.natural,F.natural,b.choose_spec])
      refine ⟨U,j,a,e,?_⟩
      change C.pull j (C.pull i _) = 0
      rw [map_sub,map_sub,C.pull_v,C.pull_v,C.pull_v,C.pull_v,sub_eq_zero]
      rcases h with h|⟨u,v⟩
      · rw [h]
      · rw [C.v_bad u,C.v_bad v]
  exact P.near_sat ((P.sat.π_eq_zero _).mp <| by
    change q z = 0; rw [w,AddMonoidHom.comp_apply,hz,map_zero])

/-- Equivalence criterion from label tests. -/
lemma weq
    (kill : ∀ (S : SmFT k) (s : S.X) x, D.bad (F.send x) →
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        C.bad (C.res i x))
    (sep : ∀ (S : SmFT k) (s : S.X) x y, F.send x = F.send y →
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        C.res i x = C.res i y ∨ C.bad (C.res i x) ∧ C.bad (C.res i y))
    (surj : ∀ (S : SmFT k) (s : S.X) y,
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        D.bad (D.res i y) ∨ ∃ x, F.send x = D.res i y) :
    F.map.Weq := by
  apply Ab.Hom.weq_of_local
  · intro S s z hz
    exact F.ker_local kill sep z hz s
  intro S s y
  refine D.dense F.map.image ?_ y s
  intro T z t
  obtain ⟨U,j,a,e,h⟩ := surj T t z
  refine ⟨U,j,a,e,?_⟩
  change ∃ x, F.map.app U x = D.pull j _
  rw [D.pull_v]
  rcases h with h|⟨x,h⟩
  · exact ⟨0,by rw [map_zero,D.v_bad h]⟩
  · exact ⟨_,by rw [← h,F.map_v]⟩

end Arrow

/-! ## Mayer–Vietoris -/

@[ext]
structure Region (C : Code k) where
  mem {S : SmFT k} (x : C.Lab S) : Prop
  closed {T S : SmFT k} (i : T ⟶ S) {x} : mem x → mem (C.res i x)

namespace Region
variable {C : Code k} (P Q : C.Region)

@[implicit_reducible]
def code : Code k where
  Lab S := {x : C.Lab S // P.mem x}
  res i x := ⟨C.res i x.1,P.closed i x.2⟩
  bad x := C.bad x.1
  unit _ := Subtype.ext (C.unit _)
  comp _ _ _ := Subtype.ext (C.comp ..)
  closed i _ h := C.closed i h

def incl : P.code.Arrow C where
  send x := x.1
  bad hx := hx
  natural _ _ := rfl

def part : C.lin.Part := P.incl.map.image

def restrict (S) : C.Span S →+ P.code.Span S :=
  C.extend (fun x => if h : P.mem x then P.code.v ⟨x,h⟩ else 0)

lemma restrict_v (x : C.Lab S) :
    P.restrict S (C.v x) = if h : P.mem x then P.code.v ⟨x,h⟩ else 0 :=
  C.extend_v _ (fun _ hx => by split; exact P.code.v_bad hx; rfl) x

lemma part_le {T : C.lin.Part} (h : ∀ S x, P.mem x → C.v x ∈ T.fiber S) :
    P.part ≤ T := by
  intro S
  rintro _ ⟨z,rfl⟩
  exact P.code.mem_of_span ((T.fiber S).comap (P.incl.map.app S))
    (fun x => by rw [AddSubgroup.mem_comap,P.incl.map_v]; exact h _ _ x.2) z

lemma v_mem {x : C.Lab S} (hx : P.mem x) : C.v x ∈ P.part.fiber S :=
  ⟨_,P.incl.map_v ⟨x,hx⟩⟩

lemma restrict_incl (z : P.code.Span S) :
    P.restrict S (P.incl.map.app S z) = z :=
  DFunLike.congr_fun (P.code.hom_ext ((P.restrict _).comp (P.incl.map.app S)) (.id _)
    (fun x => by rw [AddMonoidHom.comp_apply,P.incl.map_v,P.restrict_v,dite_eq_left (show P.mem (P.incl.send x) from x.2)]; rfl)) z

lemma null_part : P.part.sub.Null ↔ P.code.lin.Null := by
  let f := P.incl.map.lift P.part (fun _ _ => ⟨_,rfl⟩)
  suffices h : f.Weq from h.null_iff.symm
  apply Ab.Hom.weq_of_local
  · intro S s z hz
    refine ⟨S,𝟙 _,inferInstanceAs (Etale (𝟙 _)),⟨s,rfl⟩,?_⟩
    have e : P.incl.map.app S z = 0 := congrArg (P.part.ι.app S) hz
    rw [Ab.unit,← P.restrict_incl z,e,map_zero]
  · rintro S s ⟨_,z,rfl⟩
    refine ⟨S,𝟙 _,inferInstanceAs (Etale (𝟙 _)),⟨s,rfl⟩,z,?_⟩
    rw [Ab.unit]
    rfl

private lemma eq_part {P Q : C.lin.Part} (h : P ≤ Q) (g : Q ≤ P) : P = Q := by
  cases P; cases Q
  exact Ab.Part.mk.injEq .. |>.mpr (funext fun S => (h S).antisymm (g S))

def inf : C.Region where
  mem x := P.mem x ∧ Q.mem x
  closed i _ h := ⟨P.closed i h.1, Q.closed i h.2⟩

def sup : C.Region where
  mem x := P.mem x ∨ Q.mem x
  closed i _ := Or.imp (P.closed i) (Q.closed i)

lemma inf_part : (P.inf Q).part = P.part.inf Q.part := by
  apply eq_part
  · exact part_le _ (fun _ _ h => ⟨P.v_mem h.1, Q.v_mem h.2⟩)
  · intro S
    rintro z ⟨⟨x,e⟩,y,rfl⟩
    have he : P.incl.map.app S (P.restrict S (Q.incl.map.app S y)) = Q.incl.map.app S y := by
      rw [← e,P.restrict_incl]
    rw [← he]
    refine Q.code.mem_of_span (((P.inf Q).part.fiber S).comap ((P.incl.map.app S).comp
      ((P.restrict S).comp (Q.incl.map.app S)))) ?_ y
    intro w
    rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      Q.incl.map_v,P.restrict_v]
    split
    · rw [P.incl.map_v]; exact (P.inf Q).v_mem ⟨‹_›,w.2⟩
    · rw [map_zero]; exact zero_mem _

lemma sup_part : (P.sup Q).part = P.part.sup Q.part := by
  apply eq_part
  · refine part_le _ ?_
    rintro S x (h|h)
    · exact AddSubgroup.mem_sup_left (P.v_mem h)
    · exact AddSubgroup.mem_sup_right (Q.v_mem h)
  · have p : P.part ≤ (P.sup Q).part := part_le _ (fun _ _ h => v_mem _ (Or.inl h))
    have q : Q.part ≤ (P.sup Q).part := part_le _ (fun _ _ h => v_mem _ (Or.inr h))
    exact fun S => sup_le (p S) (q S)

lemma null_sup (p : P.code.lin.Null) (q : Q.code.lin.Null) (pq : (P.inf Q).code.lin.Null) :
    (P.sup Q).code.lin.Null := by
  rw [← null_part,sup_part]
  exact Ab.Part.null_sup (P.null_part.mpr p) (Q.null_part.mpr q)
    (by rw [← inf_part]; exact (null_part _).mpr pq)

/-- For proving the nullity of a code it's enough to deal with the
sub-code consisting of labels satisfying a condition P, if every label
étale-locally either satisfies P or is bad. -/
lemma null_of_cover (p : P.code.lin.Null)
    (cover : ∀ (S : SmFT k) (s : S.X) x,
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        C.bad (C.res i x) ∨ P.mem (C.res i x)) :
    C.lin.Null := by
  suffices h : P.part.ι.Weq from h.null_iff.mp (P.null_part.mpr p)
  have h (S : SmFT k) (x) : P.part.Near (C.v (S := S) x) := by
    intro s
    obtain ⟨T,i,e,a,d⟩ := cover S s x
    refine ⟨T,i,e,a,?_⟩
    change C.pull i _ ∈ _
    rw [C.pull_v]
    rcases d with h|h
    · rw [C.v_bad h]; exact zero_mem _
    · exact P.v_mem h
  apply Ab.Part.weq_of_dense
  intro S s x
  obtain ⟨T,i,e,a,d⟩ := C.dense P.part h x s
  exact ⟨T,i,e,a,1,one_ne_zero,by rw [one_smul]; exact d⟩

end Region

/-! ## Contraction -/

open SmFT Cylinder

structure Shrink where
  step {S : SmFT k} (t : S ⟶ line k) (x : C.Lab S) : C.Lab S
  nat {T S : SmFT k} (i : T ⟶ S) (t) (x) :
    C.res i (step t x) = step (i ≫ t) (C.res i x)
  bad {S : SmFT k} (t) {x : C.Lab S} : C.bad x → C.bad (step t x)
  start {S : SmFT k} (x : C.Lab S) : C.bad (step (S.toBase ≫ linePt 0) x)
  stop {S : SmFT k} (x : C.Lab S) : step (S.toBase ≫ linePt 1) x = x

namespace Shrink

variable {C : Code k} (h : C.Shrink)

def f (S : SmFT k) : C.Span S →+ C.Span ((path k).obj S) :=
  C.extend (fun x => C.v (h.step (fst ..) (C.res (snd ..) x)))

lemma f_v (x : C.Lab S) : h.f S (C.v x) = C.v (h.step (fst ..) (C.res (snd ..) x)) :=
  C.extend_v _ (fun _ b => C.v_bad (h.bad _ (C.closed _ b))) _

def chain : C.lin.complex ⟶ (path k).op ⋙ C.lin.complex where
  app S := Cx.single.map 0 (h.f S.unop)
  naturality S T i := by
    have e : (h.f T.unop).comp (C.pull i.unop) =
        (C.pull (prodMap (𝟙 _) i.unop)).comp (h.f S.unop) := by
      apply C.hom_ext
      intro x
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,C.pull_v,f_v,f_v,C.pull_v,
        h.nat,← C.comp,← C.comp,prodMap_fst,Category.comp_id,prodMap_snd]
    exact congrArg (Cx.single.map 0) e

lemma edge (a : k) (x : C.Lab S) :
    C.pull (seat a S) (h.f S (C.v x)) = C.v (h.step (S.toBase ≫ linePt a) x) := by
  have eq : seat a S ≫ fst _ _ = S.toBase ≫ linePt a := by
    rw [seat,Category.assoc,prodMap_fst,← Category.assoc]
    exact congrArg (· ≫ _) ((isTerminal k).hom_ext _ _)
  rw [f_v,C.pull_v,h.nat,eq,← C.comp,seat_snd,C.unit]

include h in
lemma null : C.lin.Null := by
  have a : EndAt h.chain 0 0 := by
    intro S
    have e : (C.pull (seat 0 S)).comp (h.f S) = 0 :=
      C.hom_ext _ _ (fun x => (h.edge 0 x).trans (C.v_bad (h.start _)))
    exact congrArg (Cx.single.map 0) e
  have b : EndAt h.chain 1 (𝟙 _) := by
    intro S
    have e : (C.pull (seat 1 S)).comp (h.f S) = .id _ :=
      C.hom_ext _ _ (fun x => (h.edge 1 x).trans (congrArg C.v (h.stop _)))
    exact congrArg (Cx.single.map 0) e
  intro K T j
  suffices ∀ x : (K.probe T).H C.lin.complex j, x = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  simpa using endpoints K T h.chain b a x

end Shrink
end Code
end OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH
