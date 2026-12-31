module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
# Strings on the same side

The `solo` trick can save cast hassle. If two sides are the same (have
the same order, steps and tags), replace both quakes by the solo quake
for this side (both orders equal this side's order). Strings, tags etc.
on that side are definitionally unchanged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

def QuakeShape.solo (a : S.QuakeShape) (s : Bool) : S.QuakeShape where
  order _ := a.order s
  step := a.step
  rank_one := a.rank_one
  nodup _ := a.nodup _
  mem _ := a.mem _

lemma QuakeShape.solo_ordinary (a : S.QuakeShape) (s : Bool) : (a.solo s).Ordinary := rfl

namespace Scope.Quake

def solo (q : l.Quake) (s : Bool) : l.Quake :=
  ⟨q.shape.solo s, q.tag⟩

variable {q q' q'' : l.Quake} {s t u : Bool}

lemma same_solo (q : l.Quake) (s t) : Same q s (q.solo s) t := ⟨rfl,rfl,rfl⟩

lemma same_of (h : q.shape.Ordinary) (s t) : Same q s q t := by
  refine ⟨?_, rfl, rfl⟩
  cases s <;> cases t
  exacts [rfl,h,h.symm,rfl]

namespace Same

variable (h : Same q s q' t)

lemma refl (q : l.Quake) (s : Bool) : Same q s q s := ⟨rfl,rfl,rfl⟩

include h

lemma symm : Same q' t q s := ⟨h.order.symm,h.step.symm,h.tag.symm⟩

lemma trans (h' : Same q' t q'' u) : Same q s q'' u :=
  ⟨h.order.trans h'.order,h.step.trans h'.step,h.tag.trans h'.tag⟩

lemma solo_eq : q.solo s = q'.solo t :=
  Quake.ext (QuakeShape.ext (funext fun _ => h.order) h.step) h.tag

lemma arr : q.arr s = q'.arr t := congrArg (fun q => q.arr false) h.solo_eq

lemma ordIdx (i) :
    ((q.arr s).legEquiv.symm i).val = ((q'.arr t).legEquiv.symm i).val :=
  congrArg (fun a => (a.legEquiv.symm i).val) h.arr

lemma inlet {x y} (e : Ident (q:=q) (q':=q') (s:=s) (t:=t) x y) (i) :
    inlet x i = inlet y i :=
  e.lat _ _ (h.ordIdx i)

lemma outlet {x y} (e : Ident (q:=q) (q':=q') (s:=s) (t:=t) x y) (i) :
    outlet x i = outlet y i :=
  e.lat _ _ (congrArg Nat.succ (h.ordIdx i))

end Same

/-- Vertex counts independent of quake. -/
lemma word_length_eq (q q' : l.Quake) (s t) :
    (q.profile s).word.length = (q'.profile t).word.length := by
  exact (Fintype.card_fin _).symm.trans
    ((Fintype.card_congr ((q.arr s).legEquiv.trans (q'.arr t).legEquiv.symm)).trans
      (Fintype.card_fin _))

namespace Ident

variable {x : q.String s} {y : q'.String t} {z : q''.String u}

lemma refl (x : q.String s) : Ident x x :=
  ⟨fun _ _ e => congrArg _ (Fin.ext e),fun _ => rfl⟩

lemma symm (h : Ident x y) : Ident y x :=
  ⟨fun _ _ e => (h.lat _ _ e.symm).symm,fun _ => (h.aux _).symm⟩

lemma trans (h : Ident x y) (g : Ident y z) : Ident x z where
  lat i _ e :=
    (h.lat i (Fin.cast (congrArg Nat.succ (word_length_eq ..)) i) rfl).trans (g.lat _ _ e)
  aux i := (h.aux i).trans (g.aux i)

lemma eq {x' : q.String s} (h : Ident x x') : x = x' :=
  Tags.String.ext (funext fun _ => h.lat _ _ rfl) (funext h.aux)

lemma unique {y' : q'.String t} (h : Ident x y) (g : Ident x y') : y = y' :=
  (h.symm.trans g).eq

end Ident

namespace Same

variable (h : Same q s q' t)

include h in
lemma exists_ident (x : q.String s) : ∃ y : q'.String t, Ident x y := by
  have a : ∀ x : (q.solo s).String false,
      ∃ y : (q'.solo t).String false, Ident x y := by
    rw [h.solo_eq]
    exact fun x => ⟨_,Ident.refl x⟩
  obtain ⟨y,e⟩ := a x
  exact ⟨y,e.lat,e.aux⟩

def equiv (h : Same q s q' t) : q.String s ≃ q'.String t where
  toFun x := (h.exists_ident x).choose
  invFun y := (h.symm.exists_ident y).choose
  left_inv x := (h.symm.exists_ident _).choose_spec.unique (h.exists_ident x).choose_spec.symm
  right_inv y := (h.exists_ident _).choose_spec.unique (h.symm.exists_ident y).choose_spec.symm

lemma ident_equiv (x : q.String s) : Ident x (h.equiv x) :=
  (h.exists_ident x).choose_spec

end Same

/-- No loss of sites from projection of a quake; as well as uniqueness of
mates. Expected also at exchanges with distinct tags. -/
def Complete (q : l.Quake) : Prop :=
  ∀ side, Function.Bijective (fun x : q.Pair => x.site side)

lemma ordinary_compat (h : q.shape.Ordinary) {x : q.String false} {y : q.String true} :
    q.Compat x y ↔ Ident x y := by
  constructor
  · intro e
    refine ⟨fun i j hij => e.2 _ _ ?_,e.1⟩
    rw [h,hij]
  · intro e
    refine ⟨e.aux,fun i j hij => e.lat _ _ ?_⟩
    have le (s : Bool) (k : (q.profile s).Vertex) :
        k.val ≤ (q.shape.order s).length := by
      change _ ≤ (q.arr s).order.length
      rw [← Arrangement.length_profile]
      exact Nat.lt_succ_iff.mp k.isLt
    simpa only [List.length_take,min_eq_left (le _ _)] using hij.length_eq

lemma ordinary_pair (h : q.shape.Ordinary) (x : q.Pair) (s t) : Ident (x.string s) (x.string t) := by
  have e := (ordinary_compat h).mp x.compat
  cases s <;> cases t
  exacts [.refl _,e,e.symm,.refl _]

lemma ordinary_complete (h : q.shape.Ordinary) : q.Complete := by
  intro s
  constructor
  · intro x y hxy
    have e : x.string s = y.string s := congrArg Site.string hxy
    refine Pair.ext (funext fun t => (ordinary_pair h x s t).unique ?_) (congrArg Site.label hxy)
    rw [e]
    exact ordinary_pair h ..
  · intro x
    let y t := (same_of h s t).equiv x.string
    have e t : Ident x.string (y t) := (same_of h s t).ident_equiv _
    exact ⟨⟨y,x.label,(ordinary_compat h).mpr ((e _).symm.trans (e _))⟩,Site.ext (e s).eq.symm rfl⟩

def Complete.proj (h : q.Complete) (s : Bool) : q.Pair ≃ q.Site s :=
  Equiv.ofBijective _ (h s)

end Scope.Quake

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
