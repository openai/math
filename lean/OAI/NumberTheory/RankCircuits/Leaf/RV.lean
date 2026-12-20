module

public import OAI.NumberTheory.RankCircuits.Leaf.Prob

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

variable {P A B C D I : Type*}

/-- X is determined by Y. -/
def Factors (X : P → A) (Y : P → B) : Prop :=
  ∀ ⦃x y⦄, Y x = Y y → X x = X y

@[refl] theorem Factors.refl (X : P → A) : Factors X X := fun _ _ h => h

theorem Factors.trans {X : P → A} {Y : P → B} {Z : P → C}
    (hX : Factors X Y) (hY : Factors Y Z) : Factors X Z :=
  fun _ _ h => hX (hY h)

theorem Factors.extract [Nonempty P] {X : P → A} {Y : P → B}
    (h : Factors X Y) : ∃ f : B → A, X = fun p => f (Y p) := by
  refine ⟨X ∘ Function.invFun Y, funext fun p => ?_⟩
  exact h (Function.invFun_eq ⟨p,rfl⟩).symm

def Same (X : P → A) (Y : P → B) : Prop :=
  Factors X Y ∧ Factors Y X

theorem Factors.comp {X : P → A} {Y : P → B} (h : Factors X Y) (f : A → C) :
    Factors (fun p => f (X p)) Y :=
  fun _ _ h' => congrArg f (h h')

theorem Factors.pair {X : P → A} {Y : P → B} {Z : P → C}
    (hX : Factors X Z) (hY : Factors Y Z) : Factors (fun p => (X p, Y p)) Z :=
  fun _ _ h => Prod.ext (hX h) (hY h)

theorem Factors.pi {T : I → Type*} {X : (i : I) → P → T i} {Y : P → A}
    (h : ∀ i, Factors (X i) Y) : Factors (fun p i => X i p) Y :=
  fun _ _ h' => funext fun i => h i h'

variable [Finite P] [Nonempty P]

def law (X : P → A) : Prob A := (unif P).map X

def H (X : P → A) : ℝ := (law X).entropy

def Indep (X : P → A) (Y : P → B) : Prop :=
  law (fun p => (X p,Y p)) = (law X).prod (law Y)

def Uniform [Finite A] [Nonempty A] (X : P → A) : Prop :=
  law X = unif A

theorem Uniform.equiv (e : P ≃ A) [Finite A] [Nonempty A] : Uniform (e : P → A) :=
  map_unif e

theorem Uniform.comp [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} (hx : Uniform X) {f : A → B} (hf : Uniform f) :
    Uniform (fun p => f (X p)) := by
  change (law X).map f = unif B
  rw [show law X = _ from hx]
  exact hf

theorem Uniform.fst [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.fst A B) := by
  rw [Uniform, law, ← prod_unif, Prob.map_fst]

theorem Uniform.snd [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.snd A B) := by
  rw [Uniform, law, ← prod_unif, Prob.map_snd]

theorem Uniform.map [Finite A] [Nonempty A]
    {X : P → A} (h : Uniform X) (Y : A → B) :
    law (fun p => Y (X p)) = law Y := by
  change (law X).map Y = (unif A).map Y
  exact congrArg (·.map Y) h

@[symm] theorem Indep.symm {X : P → A} {Y : P → B}
    (h : Indep X Y) : Indep Y X := by
  change (law (fun p => (X p,Y p))).map Prod.swap = _
  rw [show law _ = _ from h]
  apply Prob.ext
  intro f
  exact (unif P).avg_comm (unif P) (fun p q => f (Y q,X p))

theorem Indep.of {X : P → A} {Y : P → B} (h : Indep X Y)
    {Z : P → C} {W : P → D}
    (hz : Factors Z X) (hw : Factors W Y) : Indep Z W := by
  obtain ⟨f,rfl⟩ := hz.extract
  obtain ⟨g,rfl⟩ := hw.extract
  change (law (fun p => (X p,Y p))).map (fun z => (f z.1, g z.2)) = _
  rw [show law _ = _ from h]
  rfl

theorem Indep.pull {X : P → A} {Y : P → B} (h : Indep X Y)
    {S : C → P} [Finite C] [Nonempty C] (hs : Uniform S) :
    Indep (fun p => X (S p)) (fun p => Y (S p)) := by
  rw [Indep, hs.map, hs.map, hs.map (fun p => (X p, Y p))]
  exact h

theorem Indep.uniform_pair [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} {Y : P → B} (h : Indep X Y) (hx : Uniform X) (hy : Uniform Y) :
    Uniform (fun p => (X p,Y p)) := by
  rw [Uniform, show law _ = _ from h, show law X = _ from hx, show law Y = _ from hy,
    prod_unif]

theorem Indep.of_uniform [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X : P → A} {Y : P → B} (h : Uniform (fun p => (X p,Y p))) :
    Indep X Y := by
  have hx : Uniform X := h.comp Uniform.fst
  have hy : Uniform Y := h.comp Uniform.snd
  rw [Indep, show law _ = _ from h, show law X = _ from hx, show law Y = _ from hy, prod_unif]

theorem Indep.fst_snd [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Indep (@Prod.fst A B) (@Prod.snd A B) :=
  Indep.of_uniform (Uniform.equiv (Equiv.refl _))

variable {T : I → Type*}

omit [Finite P] [Nonempty P] in
/-- Joint reading on a subset. -/
def join (X : ∀ i, P → T i) (s : Set I) (p : P) (i : s) : T i := X i p

/-- Independence across every cut of a family. -/
def Mutual (X : ∀ i, P → T i) : Prop :=
  ∀ s, Indep (join X s) (join X sᶜ)

theorem Mutual.pull {X : ∀ i, P → T i} (h : Mutual X)
    {S : C → P} [Finite C] [Nonempty C] (hs : Uniform S) :
    Mutual (fun i p => X i (S p)) :=
  fun s => (h s).pull hs

theorem Mutual.of {X : ∀ i, P → T i} (h : Mutual X)
    {U : I → Type*} {Y : ∀ i, P → U i} (hy : ∀ i, Factors (Y i) (X i)) :
    Mutual Y := by
  have a (s) : Factors (join Y s) (join X s) :=
    fun _ _ h' => funext fun i => hy i (congrFun h' i)
  exact fun s => (h s).of (a s) (a sᶜ)

variable [Finite I] [∀ i, Finite (T i)] [∀ i, Nonempty (T i)]

theorem Mutual.pi : Mutual (fun i (p : ∀ i, T i) => p i) := by
  classical
  intro s
  apply Indep.of_uniform
  exact Uniform.equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) T)

theorem Mutual.of_uniform {X : ∀ i, P → T i} (h : Uniform (fun p i => X i p)) :
    Mutual X :=
  .pull Mutual.pi h

end OAI.NumberTheory.RankCircuits.Leaf
