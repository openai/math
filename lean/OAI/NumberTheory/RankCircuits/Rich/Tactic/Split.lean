module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichRules
universe u v

section

variable {I : Obj.{u}} (α : I → Sort v)

/-- Generic (nondependent) ite rule. -/
@[rich_reduce] def IfRule (P : (∀ i, α i) → Prop) :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)] (x y : ∀ i, α i),
    IsPredicate p → P x → P y →
    P (fun i => if p i then x i else y i)

variable (P : ∀ (J : Obj.{u}) (r : J → I), (∀ j, α (r j)) → Prop)

/-- Generic dite rule. Roughly: for a family built by cases (internal
predicate), it suffices to handle each branch after internal reindexing
to land in that case. -/
@[rich_reduce] def DifRule :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)]
    (x : ∀ i, p i → α i) (y : ∀ i, ¬p i → α i),
    IsPredicate p →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, p (r j),
      P J r (fun j => x (r j) (h j))) →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, ¬p (r j),
      P J r (fun j => y (r j) (h j))) →
    P I (fun i => i) (fun i => if h : p i then x i h else y i h)

variable {α P}

theorem DifRule.of_split (split : ∀ (q : IPred I) {x : ∀ i, α i},
    P (ISub q) ival (fun a => x (ival a)) →
    P (ISub (otherSide q)) ival (fun a => x (ival a)) →
    P I (fun i => i) x) : DifRule α P := by
  rintro p _ x y ⟨q,hq⟩ l r
  apply split q
  · have h : ∀ a : ISub q, p (ival a) := fun a => (hq _).mpr (ival_mem a)
    simpa only [dite_eq_left (h _)] using l _ ival (by is_internal) h
  · have h : ∀ a : ISub (otherSide q), ¬p (ival a) :=
      fun a => mt (hq _).mp (mem_other.mp (ival_mem a))
    simpa only [dite_eq_right (h _)] using r _ ival (by is_internal) h

theorem DifRule.ifRule (rule : DifRule α P)
    (pull : ∀ {x}, P I (fun i => i) x →
      ∀ (J : Obj.{u}) (r : J → I), IsInternal r → P J r (fun j => x (r j))) :
    IfRule α (P I (fun i => i)) := by
  intro p _ x y hp hx hy
  exact rule p (fun i _ => x i) (fun i _ => y i) hp
    (fun _ _ h _ => pull hx _ _ h) (fun _ _ h _ => pull hy _ _ h)

end

/-- For nondependent data, upgrade ite + pullback rules to splitting:
if both pieces nonempty, use retractions. -/
theorem split_of_ifRule {I : Obj.{u}} {α : Sort v}
    (P : ∀ J : Obj.{u}, (J → α) → Prop)
    (hi : IfRule (fun _ => α) (P I))
    (pull : ∀ {J x}, P J x → ∀ r : I ⟶ᵢ J, P I (fun i => x (r i)))
    (q : IPred I) {x : I → α}
    (l : P (ISub q) (fun a => x (ival a))) (r : P (ISub (otherSide q)) (fun a => x (ival a))) :
    P I x := by
  classical
  have full {p : IPred I} (h : P (ISub p) (fun a => x (ival a))) (e : ∀ i, i ∈ p) :
      P I x := by
    obtain ⟨r,er⟩ : ∃ r : I ⟶ᵢ ISub p, ∀ i, ival (r i) = i := by
      standardize with e; exact ⟨fun i => ⟨i,e i⟩,fun _ => rfl⟩
    simpa only [er] using pull h r
  by_cases h : ∀ i, i ∈ q
  · exact full l h
  by_cases g : ∀ i, i ∈ otherSide q
  · exact full r g
  obtain ⟨a,b,ha,hb⟩ :
      ∃ a : I ⟶ᵢ ISub q, ∃ b : I ⟶ᵢ ISub (otherSide q),
        (∀ i, i ∈ q → ival (a i) = i) ∧ (∀ i, i ∉ q → ival (b i) = i) := by
    standardize with h g
    classical
    push Not at h g
    obtain ⟨j,hj⟩ := g
    obtain ⟨k,hk⟩ := h
    refine ⟨fun i => if hi : q i then ⟨i,hi⟩ else ⟨j,hj⟩,
      fun i => if hi : q i then ⟨k,hk⟩ else ⟨i,hi⟩,?_,?_⟩
    · intro i e; simp [e]
    · intro i e; simp [e]
  have eq : (fun i => if i ∈ q then x (ival (a i)) else x (ival (b i))) = x := by
    funext i; split
    · exact congrArg x (ha i ‹_›)
    · exact congrArg x (hb i ‹_›)
  exact eq ▸ hi (fun i => i ∈ q) _ _ ⟨q, fun _ => .rfl⟩ (pull l a) (pull r b)

end RichRules

open RichRules
universe u v
variable {I : Obj} {G : Scale}

theorem Reward.split (q : IPred I) {x : I → G.R}
    (l : Reward (fun a : ISub q => x (ival a)))
    (r : Reward (fun a : ISub (otherSide q) => x (ival a))) : Reward x :=
  split_of_ifRule (fun _ => Reward)
    (fun _ _ _ _ hp ha hb => Reward.ite ha hb hp)
    (fun h r => Reward.pull h r) q l r

theorem Global.split (q : IPred I) {x : I → G.R}
    (l : Global (fun a : ISub q => x (ival a)))
    (r : Global (fun a : ISub (otherSide q) => x (ival a))) : Global x :=
  split_of_ifRule (fun _ => Global)
    (fun _ _ _ _ hp ha hb => Global.ite ha hb hp)
    (fun h r => Global.pull h r) q l r

theorem Penalty.split (q : IPred I) {x : I → G.R}
    (l : Penalty (fun a : ISub q => x (ival a)))
    (r : Penalty (fun a : ISub (otherSide q) => x (ival a))) : Penalty x :=
  Reward.split q l r

theorem TwoWay.split (q : IPred I) {x : I → G.R}
    (l : TwoWay (fun a : ISub q => x (ival a)))
    (r : TwoWay (fun a : ISub (otherSide q) => x (ival a))) : TwoWay x :=
  ⟨.split q l.1 r.1,.split q l.2 r.2⟩

theorem Knotted.split {α : I → Sort u} (q : IPred I) {x : ∀ i, α i}
    (l : Knotted (fun a : ISub q => x (ival a)))
    (r : Knotted (fun a : ISub (otherSide q) => x (ival a))) : Knotted x :=
  OnKernel.split q l r

theorem IsInternal.split {M : Obj} (q : IPred I) {x : I → M}
    (l : IsInternal (fun a : ISub q => x (ival a)))
    (r : IsInternal (fun a : ISub (otherSide q) => x (ival a))) : IsInternal x := by
  refine split_of_ifRule (fun _ => IsInternal) ?_
    (fun h r => IsInternal.comp h (isInternal_arr r)) q l r
  rintro p _ _ _ ⟨p',hp⟩ ⟨a,rfl⟩ ⟨b,rfl⟩
  classical
  simpa only [hp] using
    show IsInternal (fun i => if i ∈ p' then a i else b i) from (by is_internal)

theorem Boxed.split {D : I → Obj} (q : IPred I) {x : ∀ i, D i}
    (l : Boxed (fun a : ISub q => x (ival a)))
    (r : Boxed (fun a : ISub (otherSide q) => x (ival a))) : Boxed x :=
  IsInternal.split q l r

theorem IsPredicate.split (q : IPred I) {x : I → Prop}
    (l : IsPredicate (fun a : ISub q => x (ival a)))
    (r : IsPredicate (fun a : ISub (otherSide q) => x (ival a))) : IsPredicate x :=
  (predicate_iff x).mpr
    (IsInternal.split q ((predicate_iff _).mp l) ((predicate_iff _).mp r))

section

@[rich] theorem Reward.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Reward) :=
  DifRule.of_split Reward.split

@[rich] theorem Reward.ifRule : IfRule (fun _ : I => G.R) Reward :=
  (Reward.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

@[rich] theorem Penalty.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Penalty) :=
  DifRule.of_split Penalty.split

@[rich] theorem Penalty.ifRule : IfRule (fun _ : I => G.R) Penalty :=
  (Penalty.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

@[rich] theorem TwoWay.difRule : DifRule (fun _ : I => G.R) (fun _ _ => TwoWay) :=
  DifRule.of_split TwoWay.split

@[rich] theorem TwoWay.ifRule : IfRule (fun _ : I => G.R) TwoWay :=
  (TwoWay.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

@[rich] theorem Global.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Global) :=
  DifRule.of_split Global.split

@[rich] theorem Global.ifRule : IfRule (fun _ : I => G.R) Global :=
  (Global.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section

@[rich] theorem IsPredicate.difRule : DifRule (fun _ : I => Prop) (fun _ _ => IsPredicate) :=
  DifRule.of_split IsPredicate.split

@[rich] theorem IsPredicate.ifRule : IfRule (fun _ : I => Prop) IsPredicate :=
  (IsPredicate.difRule (I := I)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {D : I → Obj}

@[rich] theorem Boxed.difRule : DifRule (fun i => (D i).El) (fun _ _ => Boxed) :=
  DifRule.of_split Boxed.split

@[rich] theorem Boxed.ifRule : IfRule (fun i => (D i).El) Boxed :=
  (Boxed.difRule (D := D)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {α : I → Sort u}

@[rich] theorem Knotted.difRule : DifRule α (fun _ _ => Knotted) :=
  DifRule.of_split Knotted.split

@[rich] theorem Knotted.ifRule : IfRule α Knotted :=
  (Knotted.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

@[rich] theorem Petit.difRule : DifRule α (fun _ _ => Petit) :=
  DifRule.of_split Petit.split

@[rich] theorem Petit.ifRule : IfRule α Petit :=
  (Petit.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
  {U : RSpace} [∀ i, RLaw (α i) U]

@[rich] theorem Richly.difRule : DifRule α (fun _ _ => Richly) :=
  DifRule.of_split (fun q => Richly.split q)

@[rich] theorem Richly.ifRule : IfRule α Richly :=
  (Richly.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end
