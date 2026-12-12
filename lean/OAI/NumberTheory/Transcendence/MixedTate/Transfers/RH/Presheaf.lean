module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.System

/-!
## Degree-zero API for DA probes

Helpers for calculations with abelian presheaves and the question
whether they are zero in rational étale motives.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH

open DAK

variable {k : Type} [Field k]

/-- Lightweight notation for presheaves of abelian groups. -/
structure Ab (k : Type) [Field k] where
  obj (S : SmFT k) : Type
  [inst (S) : AddCommGroup (obj S)]
  res {T S : SmFT k} (i : T ⟶ S) : obj S →+ obj T
  unit {S} (x : obj S) : res (𝟙 S) x = x
  comp {U T S} (i : U ⟶ T) (j : T ⟶ S) (x : obj S) : res (i ≫ j) x = res i (res j x)

attribute [instance] Ab.inst

namespace Ab

@[ext]
structure Hom (A B : Ab k) where
  app (S) : A.obj S →+ B.obj S
  natural {T S} (i : T ⟶ S) (x) : app T (A.res i x) = B.res i (app S x)

variable {A B C : Ab k}

def Hom.id (A : Ab k) : Hom A A where
  app _ := .id _
  natural _ _ := rfl

def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C where
  app S := (g.app S).comp (f.app S)
  natural _ _ := by rw [AddMonoidHom.comp_apply, f.natural, g.natural]; rfl

@[implicit_reducible]
def complex (A : Ab k) : (SmFT k)ᵒᵖ ⥤ Cx.{0} where
  obj S := Cx.single 0 (A.obj S.unop)
  map i := Cx.single.map 0 (A.res i.unop)
  map_id _ := Cx.Hom.ext fun _ _ => Cx.single.ext (A.unit _)
  map_comp _ _ := Cx.Hom.ext fun _ _ => Cx.single.ext (A.comp ..)

def Hom.map (f : Hom A B) : A.complex ⟶ B.complex where
  app S := Cx.single.map 0 (f.app S.unop)
  naturality _ _ _ := Cx.Hom.ext fun _ _ => Cx.single.ext (f.natural ..)

def Null (A : Ab k) : Prop :=
  ∀ (K : System k) (T), (K.probe T).Null A.complex

def Hom.Weq (f : Hom A B) : Prop :=
  ∀ (K : System k) (T), (K.probe T).Weq f.map

lemma Hom.Weq.id (A : Ab k) : (Hom.id A).Weq := fun _ _ => Probe.weq_id _ A.complex

lemma Hom.Weq.comp {g : Hom B C} {f : Hom A B}
    (hg : g.Weq) (hf : f.Weq) : (g.comp f).Weq :=
  fun _ _ => Probe.weq_comp _ (hf _ _) (hg _ _)

lemma Hom.Weq.cancel {g : Hom B C} {f : Hom A B}
    (hf : f.Weq) (h : (g.comp f).Weq) : g.Weq :=
  fun _ _ => (Probe.weq_after _ (hf _ _) _).mp (h _ _)

lemma Hom.Weq.null_iff {f : Hom A B} (h : f.Weq) : A.Null ↔ B.Null :=
  forall_congr' fun _ => forall_congr' fun _ => Probe.null_congr _ (h _ _)

lemma null_etale_rational
    (h : ∀ (S) (s : (S : SmFT k).X) (x : A.obj S),
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom)
        (n : ℕ), n ≠ 0 ∧ n • A.res i x = 0) : A.Null := by
  intro K
  apply K.etale
  intro S d x s
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  obtain ⟨T,i,e,⟨t,hst⟩,n,hn,hy⟩ := h S s (Cx.single.val x)
  refine ⟨T,i,t,n,e,hst,hn,?_⟩
  let f := A.complex.map i.op
  rw [Cx.Hom.H_cl _ hx]
  have c (y : (A.complex.obj (op T)).E d) : (A.complex.obj (op T)).Cycle y := Cx.single.cycle _
  let add := AddMonoidHom.mk' (A.complex.obj (op T) |>.cl (i := d)) (fun _ _ => Cx.cl_add (c _) (c _))
  change n • add _ = 0
  rw [← map_nsmul]
  have eq : n • f.f d x = 0 := Cx.single.ext (by rw [map_nsmul, map_zero]; exact hy)
  rw [eq, map_zero]

lemma null_of_zero (h : ∀ S (x : A.obj S), x = 0) : A.Null := by
  refine null_etale_rational (fun S s x => ⟨S,𝟙 _,?_,⟨s,rfl⟩,1,one_ne_zero,h ..⟩)
  change Etale (𝟙 _)
  infer_instance

structure SES (f : Hom A B) (g : Hom B C) : Prop where
  inj S : Injective (f.app S)
  exact S : Exact (f.app S) (g.app S)
  surj S : Surjective (g.app S)

namespace SES
variable {f : Hom A B} {g : Hom B C} (h : SES f g)
include h

lemma rows : ExactRows f.map g.map := by
  intro S
  constructor
  · intro i x y e
    exact Cx.single.ext <| h.inj _ (congrArg Cx.single.val e)
  · intro i y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (h.exact S.unop (Cx.single.val y)).mp (congrArg Cx.single.val hy)
      exact ⟨Cx.single.mk' x (fun ne => h.inj _ <| by
        rw [hx,Cx.single.val_zero_of_ne y ne,map_zero]), Cx.single.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Cx.single.ext <| (h.exact S.unop).apply_apply_eq_zero _
  · intro i z
    by_cases e : i = 0
    · subst i
      obtain ⟨y,hy⟩ := h.surj _ (Cx.single.val z)
      exact ⟨Cx.single.mk _ y, Cx.single.ext hy⟩
    · exact ⟨0,(Cx.single.subsingleton e).allEq ..⟩

lemma left : f.Weq ↔ C.Null :=
  forall_congr' fun K => forall_congr' fun T => ((K.probe T).les h.rows).bijective_f_iff

lemma right : g.Weq ↔ A.Null :=
  forall_congr' fun K => forall_congr' fun T => ((K.probe T).les h.rows).bijective_g_iff

end SES

/-- Subpresheaf. -/
structure Part (A : Ab k) where
  fiber (S) : AddSubgroup (A.obj S)
  closed {T S} (i : T ⟶ S) {x} : x ∈ fiber S → A.res i x ∈ fiber T

namespace Part

@[implicit_reducible]
def sub (P : Part A) : Ab k where
  obj S := P.fiber S
  res i := ((A.res i).comp (P.fiber _).subtype).codRestrict _ (fun x => P.closed i x.2)
  unit _ := Subtype.ext <| A.unit _
  comp _ _ _ := Subtype.ext <| A.comp ..

@[implicit_reducible]
def quot (P : Part A) : Ab k where
  obj S := A.obj S ⧸ P.fiber S
  res i := QuotientAddGroup.map _ _ (A.res i) (fun _ => P.closed i)
  unit x := QuotientAddGroup.induction_on x fun _ =>
    congrArg (QuotientAddGroup.mk' _) (A.unit _)
  comp i j x := QuotientAddGroup.induction_on x fun _ =>
    congrArg (QuotientAddGroup.mk' _) (A.comp i j _)

def ι (P : Part A) : Hom P.sub A where
  app S := (P.fiber S).subtype
  natural _ _ := rfl

def π (P : Part A) : Hom A P.quot where
  app S := QuotientAddGroup.mk' (P.fiber S)
  natural _ _ := rfl

lemma π_surj (P : Part A) (S) : Surjective (P.π.app S) := QuotientAddGroup.mk'_surjective _

lemma π_eq_zero (P : Part A) {S} (x) : P.π.app S x = 0 ↔ x ∈ P.fiber S :=
  QuotientAddGroup.eq_zero_iff _

lemma ses (P : Part A) : SES P.ι P.π where
  inj _ := Subtype.val_injective
  exact S x := (P.π_eq_zero x).trans
    ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
  surj := P.π_surj

lemma weq_of_dense (P : Part A)
    (h : ∀ (S) (s : (S : SmFT k).X) (x : A.obj S),
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom)
        (n : ℕ), n ≠ 0 ∧ n • A.res i x ∈ P.fiber T) : P.ι.Weq := by
  apply P.ses.left.mpr
  apply null_etale_rational
  intro S s x
  obtain ⟨x,rfl⟩ := P.π_surj S x
  obtain ⟨T,i,a,b,n,ne,c⟩ := h S s x
  refine ⟨T,i,a,b,n,ne,?_⟩
  rw [← P.π.natural, ← map_nsmul, π_eq_zero]
  exact c

instance : Preorder (Part A) := .lift Part.fiber

def inf (P Q : Part A) : Part A where
  fiber S := P.fiber S ⊓ Q.fiber S
  closed i _ hx := ⟨P.closed i hx.1,Q.closed i hx.2⟩

def sup (P Q : Part A) : Part A where
  fiber S := P.fiber S ⊔ Q.fiber S
  closed i := by
    rintro _ h
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp h
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_,P.closed i hx,_,Q.closed i hy,rfl⟩

variable {P Q : Part A}

def incl (h : P ≤ Q) : Hom P.sub Q.sub where
  app S := AddSubgroup.inclusion (h S)
  natural _ _ := rfl

def previous (_h : P ≤ Q) : Part Q.sub where
  fiber S := (P.fiber S).comap (Q.fiber S).subtype
  closed i _ hx := P.closed i hx

lemma ses_step (h : P ≤ Q) : SES (incl h) (previous h).π where
  inj S _ _ e := Subtype.ext (congrArg (Q.ι.app S) e)
  exact S x := ((previous h).π_eq_zero x).trans
    ⟨fun hx => ⟨⟨x.1,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
  surj := (previous h).π_surj

lemma null_sup (p : P.sub.Null) (q : Q.sub.Null) (pq : (P.inf Q).sub.Null) :
    (P.sup Q).sub.Null := by
  have i : P ≤ P.sup Q := fun _ => le_sup_left
  have j : Q ≤ P.sup Q := fun _ => le_sup_right
  have k' : P.inf Q ≤ Q := fun _ => inf_le_right
  let r := (previous i).π.comp (incl j)
  have t : SES (incl k') r := by
    constructor
    · exact (ses_step k').inj
    · intro S x
      change (previous i).π.app S _ = _ ↔ _
      rw [π_eq_zero]
      constructor
      · intro h
        exact ⟨⟨x.1,h,x.2⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact y.2.1
    · intro S z
      obtain ⟨z,rfl⟩ := (previous i).π_surj S z
      obtain ⟨x,hx,y,hy,e⟩ := AddSubgroup.mem_sup.mp z.2
      let u := (incl i).app S ⟨x,hx⟩
      have hu : (previous i).π.app S u = 0 := ((previous i).π_eq_zero _).mpr hx
      refine ⟨⟨y,hy⟩,?_⟩
      rw [show z = u + (incl j).app S ⟨y,hy⟩ from Subtype.ext e.symm,map_add,hu,zero_add]
      rfl
  exact ((ses_step i).right.mpr p).null_iff.mpr ((t.right.mpr pq).null_iff.mp q)

end Part

def Hom.kernel (f : Hom A B) : Part A where
  fiber S := (f.app S).ker
  closed i _ hx := (f.natural i _).trans ((congrArg _ hx).trans (map_zero _))

def Hom.image (f : Hom A B) : Part B where
  fiber S := (f.app S).range
  closed i := by rintro _ ⟨x,rfl⟩; exact ⟨_,f.natural i x⟩

def Hom.lift (f : Hom A B) (P : Part B) (h : ∀ S x, f.app S x ∈ P.fiber S) :
    Hom A P.sub where
  app S := (f.app S).codRestrict _ (h S)
  natural i x := Subtype.ext (f.natural i x)

lemma Hom.weq_of_local (f : Hom A B)
    (inj : ∀ (S : SmFT k) (s : S.X) x, f.app S x = 0 →
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        A.res i x = 0)
    (surj : ∀ (S : SmFT k) (s : S.X) (y : B.obj S),
      ∃ (T : SmFT k) (i : T ⟶ S) (_ : Etale i.base.hom) (_ : s ∈ Set.range i.base.hom),
        B.res i y ∈ Set.range (f.app T)) : f.Weq := by
  let g := f.lift f.image (fun _ _ => ⟨_,rfl⟩)
  have h : SES f.kernel.ι g := by
    constructor
    · exact fun _ => Subtype.val_injective
    · intro S x
      constructor
      · intro e
        exact ⟨⟨x,congrArg (f.image.ι.app S) e⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact Subtype.ext y.2
    · rintro S ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩
  refine Weq.comp (f.image.weq_of_dense ?_) (h.right.mpr (null_etale_rational ?_))
  · intro S s y
    obtain ⟨T,i,a,b,c⟩ := surj S s y
    exact ⟨T,i,a,b,1,one_ne_zero, by rw [one_smul]; exact c⟩
  · intro S s x
    obtain ⟨T,i,a,b,c⟩ := inj S s x.1 x.2
    exact ⟨T,i,a,b,1,one_ne_zero, by rw [one_smul]; exact Subtype.ext c⟩

/-! ## Exhaustive filtrations -/

namespace Part

variable (P : ℕ → Part A) (hp : ∀ n, P n ≤ P (n+1))

def limit (hp : ∀ n, P n ≤ P (n+1)) : Part A where
  fiber S := ⨆ n, (P n).fiber S
  closed i S := by
    have d : ∀ T, Directed (· ≤ ·) (fun n => (P n).fiber T) :=
      fun T => (monotone_nat_of_le_succ (fun n => hp n T)).directed_le
    rw [AddSubgroup.mem_iSup_of_directed (d _), AddSubgroup.mem_iSup_of_directed (d _)]
    rintro ⟨n,x⟩
    exact ⟨n,(P n).closed i x⟩

lemma le_limit (n) : P n ≤ limit P hp := fun S => le_iSup (fun m => (P m).fiber S) n

lemma weq_limit (hw : ∀ n, (incl (hp n)).Weq) :
    (incl (le_limit P hp 0)).Weq := by
  let t n := (incl (hp n)).map
  let i n := (incl (le_limit P hp n)).map
  have monotone : Monotone P := monotone_nat_of_le_succ hp
  have steps {a b} (e : a ≤ b) : Probe.steps t e = (incl (monotone e)).map := by
    induction e with
    | refl => rw [Probe.steps_refl]; rfl
    | step e ih => rw [Probe.steps_succ t e, ih]; rfl
  have c S : Cx.IsHColim (fun _ _ e => (Probe.steps t e).app S) (fun n => (i n).app S) := by
    intro j
    apply IsDirectLimit.of_add
    · intro n x
      dsimp only
      rw [Probe.steps_refl]
      simp
    · intro a b u h g x
      dsimp only
      rw [Probe.steps_trans t h g,NatTrans.comp_app,Cx.comp_H]
      rfl
    · intro a b h x
      dsimp only
      rw [steps, ← AddMonoidHom.comp_apply, ← Cx.comp_H]
      rfl
    · intro z
      obtain ⟨x,hx,rfl⟩ := Cx.cl_surj z
      obtain ⟨n,hn⟩ := (AddSubgroup.mem_iSup_of_directed
        (monotone_nat_of_le_succ (fun n => hp n S.unop)).directed_le).mp (Cx.single.val x).2
      refine ⟨n, Cx.cl _ (Cx.single.mk' ⟨_,hn⟩ (fun ne =>
        Subtype.ext (congrArg ((limit P hp).ι.app S.unop) (Cx.single.val_zero_of_ne x ne)))), ?_⟩
      rw [Cx.Hom.H_cl]
      · rfl
      · exact Cx.single.cycle _
    · intro n x hx
      obtain ⟨x,h,rfl⟩ := Cx.cl_surj x
      rw [Cx.Hom.H_cl _ h] at hx
      replace hx := congrArg (fun y => ((limit P hp).ι.app S.unop) (Cx.single.val y))
        ((Cx.single.bdry _).mp ((Cx.cl_eq_zero (Cx.single.cycle _)).mp hx))
      have : x = 0 := Cx.single.ext <| Subtype.ext <|
        hx
      exact ⟨n,le_rfl,by rw [this,Cx.cl_zero,map_zero]⟩
  intro K T j
  let F := K.probe T
  have d := F.colim t i (fun _ => rfl) c j
  have bij (n) : Bijective (F.map (Probe.steps t (Nat.zero_le n)) j) := by
    induction n with
    | zero => rw [Probe.steps_refl]; exact F.weq_id _ j
    | succ n ih =>
      rw [Probe.steps_succ t (Nat.zero_le n), F.map_comp]
      exact (hw n K T j).comp ih
  constructor
  · intro x y h
    obtain ⟨n,_,_,e⟩ := d.eq_iff.mp (show F.map (i 0) j x = _ from h)
    exact (bij n).1 e
  · intro x
    obtain ⟨n,y,rfl⟩ := d.surj x
    obtain ⟨y,rfl⟩ := (bij n).2 y
    exact ⟨y,(d.comm _ y).symm⟩

end Part
end Ab
end OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH
