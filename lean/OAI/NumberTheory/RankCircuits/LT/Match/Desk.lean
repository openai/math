module
public import OAI.NumberTheory.RankCircuits.LT.Match.Ledger
public import OAI.NumberTheory.RankCircuits.LT.Match.Disjoint

/-! A ledger of matching rules on disjoint zones. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

abbrev Parcel (K : Type) [Field K] [NumberField K] := Amp (GL2 (Ade K))

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- A verified matched pair on a zone. -/
structure Stamp (t : Flight F E) (s : Set (Place F)) (A : Parcel E) (B : Parcel F) : Prop where
  hi : A.Local (Place.under t.i ⁻¹' s)
  lo : B.Local s
  ok : t.Matches A B

/-- A region policy for accepting factors. -/
structure Rule (t : Flight F E) (α : Type) (s : Set (Place F)) where
  takes : Set α → Parcel E → Parcel F → Prop
  mul {c d A B C D} : takes c A B → takes d C D → Disjoint c d → takes (c ∪ d) (A*C) (B*D)
  check {c A B} : takes c A B → Stamp t s A B

/-- A desk is an array of rules. -/
structure Desk (t : Flight F E) (α ι : Type) where
  zone : ι → Set (Place F)
  sep : Pairwise fun i j => Disjoint (zone i) (zone j)
  rule (i : ι) : Rule t α (zone i)

variable {t : Flight F E} {α ι : Type} {s : Set (Place F)}

namespace Desk
variable (D : Desk t α ι)

def ledger : Ledger ι α (Parcel E × Parcel F) where
  allows i c p := (D.rule i).takes c p.1 p.2
  mul {_} := fun a b hd => (D.rule _).mul a b hd
  commute {i j _ _ _ _} a b e := by
    have x := (D.rule i).check a
    have y := (D.rule j).check b
    exact Prod.ext (x.hi.commute y.hi ((D.sep e).preimage _)) (x.lo.commute y.lo (D.sep e))

private lemma batch_ok {M c p} (h : D.ledger.Batch M c p) :
    Stamp t (⋃ i ∈ M, D.zone i) p.1 p.2 := by
  induction h with
  | one => exact ⟨.one _, .one _, .one t⟩
  | @cons i _ _ M _ _ hr _ hi _ ih =>
    have x := (D.rule i).check hr
    have d : Disjoint (D.zone i) (⋃ j ∈ M, D.zone j) :=
      Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj =>
        D.sep (ne_of_mem_of_not_mem hj hi).symm
    rw [Set.biUnion_insert]
    refine ⟨?_, (x.lo.mono Set.subset_union_left).mul (ih.lo.mono Set.subset_union_right),
      x.ok.mul ih.ok x.hi x.lo ih.hi ih.lo d⟩
    rw [Set.preimage_union]
    exact (x.hi.mono Set.subset_union_left).mul (ih.hi.mono Set.subset_union_right)

/-- Saturated matching judgement. -/
def Safe (c : Set α) (A : Parcel E) (B : Parcel F) : Prop :=
  D.ledger.Safe (fun p => t.Matches p.1 p.2) c (A,B)

namespace Safe
variable {D} {c d : Set α} {A A' : Parcel E} {B B' : Parcel F}

lemma check (h : D.Safe c A B) : t.Matches A B :=
  Ledger.Safe.check (L:=D.ledger) (P:=fun p => t.Matches p.1 p.2) (x:=(A,B)) h fun _ _ _ b => (D.batch_ok b).ok

lemma one : D.Safe c 1 1 := Ledger.safe_one

lemma of_rule (i : ι) (h : (D.rule i).takes c A B) : D.Safe c A B :=
  Ledger.safe_of (i:=i) h

lemma mono (h : D.Safe c A B) (e : c ⊆ d) : D.Safe d A B :=
  Ledger.Safe.mono h e

lemma join (h : D.Safe c A B) (h' : D.Safe d A' B') (hd : Disjoint c d) :
    D.Safe (c ∪ d) (A*A') (B*B') :=
  Ledger.Safe.mul (x:=(A,B)) (y:=(A',B')) h h' hd

lemma mul (h : D.Safe c A B) (h' : D.Safe ∅ A' B') :
    D.Safe c (A*A') (B*B') :=
  (h.join h' (by simp)).mono (by simp)

lemma pow (h : D.Safe ∅ A B) (n : ℕ) : D.Safe ∅ (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma zero : D.Safe c 0 0 := by
  intro r s _
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, zero_mul]
  exact .zero t

lemma add (h : D.Safe c A B) (h' : D.Safe c A' B') : D.Safe c (A+A') (B+B') := by
  intro r s b
  simp only [Prod.fst_mul, Prod.snd_mul, mul_add, add_mul]
  exact (h r s b).add (h' r s b)

lemma smul (h : D.Safe c A B) (z : ℂ) : D.Safe c (z • A) (z • B) := by
  intro r s b
  simp only [Prod.fst_mul, Prod.snd_mul, mul_smul_comm, smul_mul_assoc]
  exact (h r s b).smul z

lemma sum {τ : Type*} {u : Finset τ} {a : τ → Parcel E} {b : τ → Parcel F}
    (h : ∀ i ∈ u, D.Safe c (a i) (b i)) :
    D.Safe c (∑ i ∈ u, a i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma list {τ : Type*} {l : List τ} {a : τ → Parcel E} {b : τ → Parcel F}
    (h : ∀ i ∈ l, D.Safe ∅ (a i) (b i)) :
    D.Safe ∅ (l.map a).prod (l.map b).prod := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact hi.mul (ih hl)

private lemma through {G τ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {l : Filter τ} {a : τ → Amp G} {u : Amp G}
    (ha : ∀ f, Continuous f → Tendsto (fun i => a i f) l (𝓝 (u f)))
    (r s : Amp G) {f} (hf : Continuous f) :
    Tendsto (fun i => (r*a i*s) f) l (𝓝 ((r*u*s) f)) := by
  have e (v : Amp G) :
      (r*v*s) f = v (fun y => r (fun x => s (fun z => f (x*y*z)))) := by
    rw [mul_apply _ _ hf, mul_apply _ _ (by fun_prop)]
    exact swap r v (by fun_prop)
  simp only [e]
  exact ha _ (by fun_prop)

lemma lim {τ : Type*} {l : Filter τ} [l.NeBot] {a : τ → Parcel E} {b : τ → Parcel F}
    (ha : ∀ f, Continuous f → Tendsto (fun i => a i f) l (𝓝 (A f)))
    (hb : ∀ g, Continuous g → Tendsto (fun i => b i g) l (𝓝 (B g)))
    (h : ∀ᶠ i in l, D.Safe c (a i) (b i)) : D.Safe c A B := by
  intro r s m
  simp only [Prod.fst_mul, Prod.snd_mul]
  apply Flight.Matches.iff.mpr
  intro f hf
  refine tendsto_nhds_unique_of_eventuallyEq
    (through ha r.1 s.1 (by fun_prop)) (through hb r.2 s.2 (by fun_prop)) ?_
  exact h.mono fun _ hi => (hi r s m).eval hf

end Safe
end Desk

namespace Rule
variable {A : Parcel E} {B : Parcel F}

/-- One idempotent pair. -/
def fixed (h : Stamp t s A B) (a : A*A=A) (b : B*B=B) : Rule t α s where
  takes _ X Y := X = A ∧ Y = B
  mul := by rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ _; exact ⟨a,b⟩
  check := by rintro _ _ _ ⟨rfl,rfl⟩; exact h

/-- Spend a charge once for a matched pair in an idempotent corner. -/
def once (h : Stamp t s A B) (a : A*A=A) (b : B*B=B) (i : α) : Rule t α s where
  takes c X Y := (X = A ∧ Y = B) ∨
    (i ∈ c ∧ Stamp t s X Y ∧ A*X=X ∧ X*A=X ∧ B*Y=Y ∧ Y*B=Y)
  mul := by
    rintro c d X Y X' Y' (⟨rfl,rfl⟩|⟨m,hx,p,q,r,u⟩) (⟨rfl,rfl⟩|⟨n,hy,p',q',r',u'⟩) hd
    · exact .inl ⟨a,b⟩
    · rw [p',r']
      exact .inr ⟨Or.inr n,hy,p',q',r',u'⟩
    · rw [q,u]
      exact .inr ⟨Or.inl m,hx,p,q,r,u⟩
    · exact (Set.disjoint_left.mp hd m n).elim
  check := by
    rintro _ _ _ (⟨rfl,rfl⟩|k)
    · exact h
    · exact k.2.1

/-- Arbitrary paired words. -/
def word {τ : Type*} (x : τ → Parcel E) (y : τ → Parcel F)
    (h : ∀ l : List τ, Stamp t s (l.map x).prod (l.map y).prod) : Rule t α s where
  takes _ X Y := ∃ l : List τ, X = (l.map x).prod ∧ Y = (l.map y).prod
  mul := by
    rintro _ _ _ _ _ _ ⟨l,rfl,rfl⟩ ⟨m,rfl,rfl⟩ _
    exact ⟨l ++ m, by simp⟩
  check := by rintro _ _ _ ⟨l,rfl,rfl⟩; exact h l

lemma word_take {τ : Type*} {x : τ → Parcel E} {y : τ → Parcel F}
    {h : ∀ l : List τ, Stamp t s (l.map x).prod (l.map y).prod} {c : Set α} (i : τ) :
    (word x y h).takes c (x i) (y i) :=
  ⟨[i], by simp⟩

end Rule

end OAI.NumberTheory.RankCircuits.LT.Match
