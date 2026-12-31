module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Crisp

/-!
# Lifting actions on a sparse placement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shadow Shape CategoryTheory Set

variable {k : Type} [Field k] (C : Canvas k)

abbrev Rows (i : Shape) := (C.stage i).Rows

abbrev loop (i : Shape) (g : Shape.compact C.K i) : C.Arrow i i :=
  ⟨𝟙 _,g⟩

abbrev now {i} (x : C.Rows i) : C.Plan (i := i) (𝟙 _) :=
  C.system.identityPlan x

abbrev base {i j} (f : C.Arrow i j) (p : C.Plan f) :=
  ((C.system.map f).run p).unop

theorem now_base {i} (x : C.Rows i) :
    C.base _ (C.now x) = CommAlgCat.ofHom ((C.stage i).rowMap x) :=
  congrArg Quiver.Hom.unop (C.system.run_identityPlan (i := index C.K i) x)

theorem then_base {i j l} {f : C.Arrow i j} {g : C.Arrow j l} {h}
    (e : f ≫ g = h) (p q) :
    C.base h (C.system.composePlan e p q) = C.base g q ≫ C.base f p :=
  congrArg Quiver.Hom.unop ((C.system.comp_of_eq e).run p q)

variable {C} {S : Cof}

abbrev DeckLift (p : C.Plan (C.lane S)) (u : C.K) (r : C.Plan (C.loop (mid S) u)) : Prop :=
  ∀ x, r (p x) = p x

abbrev RowLift (p : C.Plan (C.lane S)) (s : C.Rows (right S)) (r : C.Rows (mid S)) : Prop :=
  ∀ x, r (p x) = p (s x)

/-- Placement with lifting properties. -/
structure Ramp (p : C.Plan (C.lane S)) : Prop where
  deck (u) : ∃ r, DeckLift p u r
  row (s) : ∃ r, RowLift p s r
  columns : ∃ s : ℕ → C.Rows (right S), ∃ r : ℕ → C.Rows (mid S),
    (∀ n, RowLift p (s n) (r n)) ∧ ∀ {m n}, m ≠ n → ∀ x y, r m x ≠ r n y

private theorem loop_lane (u : C.K) :
    C.loop (mid S) u ≫ C.lane S = C.lane S :=
  Groups.Arr.ext (Category.id_comp (C.lane S).base) rfl

/-- Extend mapping r(p x) = p(s x) locally. -/
private theorem extend {I J T : Type} {a b : J → T}
    (p : I ↪ J) (s : I ↪ I) (q : Place a b)
    (h : ∀ x, b (p (s x)) = a (p x)) (d : ∀ x y, p x ≠ q y) :
    ∃ r : Place a b, (∀ x, r (p x) = p (s x)) ∧ ∀ y, (∃ x, r y = p (s x)) ∨ r y = q y := by
  classical
  let f y := if h : y ∈ range p then p (s h.choose) else q y
  have e x : f (p x) = p (s x) := by
    unfold f
    let m := mem_range_self (f := p) x
    rw [dite_eq_left m, p.injective m.choose_spec]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, e, ?_⟩
  · intro x y m
    unfold f at m
    split at m <;> split at m
    · rename_i i j
      rw [← i.choose_spec, ← j.choose_spec, s.injective (p.injective m)]
    · exact (d _ _ m).elim
    · exact (d _ _ m.symm).elim
    · exact q.injective m
  · intro y; change b (f y) = _
    by_cases j : y ∈ range p
    · obtain ⟨_,rfl⟩ := j
      rw [e,h]
    · rw [show f y = q y from dite_eq_right j, q.label]
  · intro y
    by_cases j : y ∈ range p
    · obtain ⟨_,rfl⟩ := j
      exact .inl ⟨_,e _⟩
    · exact .inr (dite_eq_right j)

theorem ramp_exists (C : Canvas k) (S : Cof) : ∃ p : C.Plan (C.lane S), Ramp p := by
  obtain ⟨c,dc⟩ := (C.stage (mid S)).nat_columns
  let p : (C.sub (C.lane S)).Record := (c 0).comp (C.trans (C.lane S)).plan
  have d n x y : p x ≠ c (n+1) y := dc (Nat.zero_ne_add_one _) _ _
  have mk n (s : C.Rows (right S)) : ∃ r : C.Rows (mid S),
      RowLift p s r ∧ ∀ y, (∃ x, r y = p (s x)) ∨ r y = c (n+1) y := by
    refine extend p.emb s.emb (c (n+1)) (fun x => ?_) (d n)
    change (C.stage (mid S)).color (p (s x)) = (C.stage (mid S)).color (p x)
    rw [p.label,p.label]
    exact congrArg (C.sub (C.lane S)).pull (s.label x)
  refine ⟨p, fun u => ?_, fun s => (mk 0 s).imp fun _ => And.left, ?_⟩
  · let h := C.loop (mid S) u
    let q : C.Plan h := (c 1).comp (C.trans _).plan
    refine (extend p.emb (Function.Embedding.refl _) q (fun x => ?_) (fun _ _ => d 0 _ _)).imp
      fun _ => And.left
    change (C.stage (mid S)).color (p x) = (C.sub h).pull ((C.stage (mid S)).color (p x))
    rw [p.label]
    have e := C.sub_comp h (C.lane S)
    rw [loop_lane] at e
    exact congrArg (fun a => a.pull ((C.stage (right S)).color x)) e.symm
  · obtain ⟨s,ds⟩ := (C.stage (right S)).nat_columns
    choose r hr t using fun n => mk n (s n)
    refine ⟨s,r,hr,fun {m n} i x y => ?_⟩
    rcases t m x with ⟨_,e⟩ | e <;> rcases t n y with ⟨_,j⟩ | j <;> rw [e,j]
    · exact fun k => ds i _ _ (p.injective k)
    · exact d _ _ _
    · exact (d _ _ _).symm
    · exact dc (by simpa) x y

variable {p : C.Plan (C.lane S)}

theorem RowLift.square {s : C.Rows (right S)} {r : C.Rows (mid S)} (h : RowLift p s r) :
    C.system.composePlan (Category.id_comp _) (C.now r) p =
      C.system.composePlan (Category.comp_id _) p (C.now s) :=
  Place.ext h

theorem DeckLift.square {u : C.K} {r : C.Plan (C.loop (mid S) u)} (h : DeckLift p u r) :
    ∃ e : C.loop (mid S) u ≫ C.lane S = C.lane S,
      C.system.composePlan e r p = p :=
  ⟨loop_lane u, Place.ext h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
