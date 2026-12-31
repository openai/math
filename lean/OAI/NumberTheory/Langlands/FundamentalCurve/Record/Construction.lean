module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.RecordTransport
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Placement.Coherence
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Spread

/-!
# Record theorem

Existence of coherent transport (`transport_nonempty`) for Paper 2,
fc:topos:records.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

open CategoryTheory Chart Sites

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X Y Z : Chart κ (Aff k)}
    {s : Map X Y} {a b c : X.model.Test}

namespace Build


private theorem viaChoices (P : Choice s a → Prop)
    (h : ∀ (A B : Choice s a) m, A.plan.thenPlace m = B.plan → (P A ↔ P B)) :
    ∀ A, P A → ∀ B, P B :=
  Placement.connected Choice.plan (fun p => ⟨choice _ _ p, rfl⟩) P
    (fun A B => by rintro ⟨m,e⟩; exact h A B m e)

private theorem restricts (A B : Choice s a) (m) (h : A.plan.thenPlace m = B.plan) :
    A.pt' ≫ Y.act m = B.pt' := by
  rw [← A.eqn, Category.assoc, ← s.run_post, h, B.eqn]

-- First, comparisons varying the placement but keeping the input fixed.
structure Table (s : Map X Y) (a : X.model.Test) where
  cmp (A B : Choice s a) : A.out ⟶ B.out
  refl (A) : cmp A A = 𝟙 _
  trans (A B C) : cmp A B ≫ cmp B C = cmp A C
  rule (A B : Choice s a) (m) (h : A.plan.thenPlace m = B.plan) :
    cmp A B = gen (a := A.out) (b := B.out) (𝟙 _) m (restricts A B m h)

private theorem table_exists (s : Map X Y) (a) : Nonempty (Table s a) := by
  let edge (A B : Choice s a) (h : Placement.Maps A.plan B.plan) : A.out ≅ B.out :=
    (asIso (vgen h.choose (restricts A B _ h.choose_spec)) : test A.pt' ≅ test B.pt')
  have rule (A B : Choice s a) (m) (e : A.plan.thenPlace m = B.plan) :
      (edge A B ⟨_,e⟩).hom = gen (a := A.out) (b := B.out) (𝟙 _) m (restricts A B m e) := by
    have h : Placement.Maps A.plan B.plan := ⟨_,e⟩
    have eq : m = h.choose := Shadow.Place.ext fun i =>
      A.plan.injective (DFunLike.congr_fun (e.trans h.choose_spec.symm) i)
    subst m
    rfl
  obtain ⟨cmp, id, comp, link⟩ := Placement.coherent Choice.plan
    (fun p => ⟨choice _ _ p, rfl⟩) Choice.out edge (by
      rintro A B C ⟨m,e⟩ ⟨n,e'⟩
      have both : A.plan.thenPlace (m.thenPlace n) = C.plan := by
        change (A.plan.thenPlace m).thenPlace n = C.plan
        rw [e, e']
      apply Iso.ext
      erw [Iso.trans_hom, rule _ _ _ e, rule _ _ _ e', rule _ _ _ both, gen_comp]
      rfl)
  exact ⟨{
    cmp A B := (cmp A B).hom
    refl A := congrArg Iso.hom (id A)
    trans A B C := congrArg Iso.hom (comp A B C)
    rule A B m e := by rw [link A B ⟨m,e⟩]; exact rule A B m e
  }⟩

instance (T : Table s a) (A B) : IsIso (T.cmp A B) :=
  ⟨T.cmp B A, by rw [T.trans, T.refl], by rw [T.trans, T.refl]⟩

-- Pull the target choice along the row move of a generator.
private def pull (f : rawOf a ⟶ rawOf b) (B : Choice s b) : Choice s a where
  plan := (Square.move f).thenPlace B.plan
  pt' := Square.base f ≫ B.pt'
  eqn := by
    have e : pt a ≫ X.act (Square.move f) = Square.base f ≫ pt b := Square.square f
    rw [s.run_pre, ← Category.assoc, e, Category.assoc, B.eqn]

-- Pulled choice maps directly by a generator over the identity row move.
private def direct (f : rawOf a ⟶ rawOf b) (B : Choice s b) :
    (pull f B).out ⟶ B.out :=
  gen (a := (pull f B).out) (b := B.out) (Square.base f) (.refl _)
    (by rw [Y.act_refl]; exact Category.comp_id _)

private theorem direct_comp (f : rawOf a ⟶ rawOf b) (g : rawOf b ⟶ rawOf c)
    (C : Choice s c) :
    direct f (pull g C) ≫ direct g C = direct (f ≫ g) C := by
  unfold direct
  rw [gen_comp]
  rfl

private theorem direct_vert (f : rawOf a ⟶ rawOf b) (B : Choice s b) (h : X.Vertical f) :
    IsIso (direct f B) := by
  -- For a vertical square this is the identity.
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  cases h
  change IsIso (gen (a := B.out) (b := B.out) (𝟙 _) (.refl _) _)
  erw [gen_id]
  infer_instance

section

variable (T : ∀ a, Table s a)

-- For a fixed generator direct is natural in the target choice.
private theorem natural (f : rawOf a ⟶ rawOf b) (B C : Choice s b) :
    direct f B ≫ (T b).cmp B C =
      (T a).cmp (pull f B) (pull f C) ≫ direct f C := by
  refine viaChoices (fun C => direct f B ≫ (T b).cmp B C =
    (T a).cmp (pull f B) (pull f C) ≫ direct f C) ?_ B ?_ C
  · intro A D m h
    have step : direct f A ≫ (T b).cmp A D =
        (T a).cmp (pull f A) (pull f D) ≫ direct f D := by
      have h' : (pull f A).plan.thenPlace m = (pull f D).plan :=
        congrArg (fun p : s.Plan => (Square.move f).thenPlace p) h
      rw [(T b).rule _ _ _ h, (T a).rule _ _ _ h']
      unfold direct
      erw [gen_comp, gen_comp]
      rfl
    rw [← cancel_mono ((T b).cmp A D), Category.assoc, (T b).trans,
        Category.assoc, step, ← Category.assoc, (T a).trans]
  · rw [(T b).refl, (T a).refl, Category.comp_id, Category.id_comp]

private def raw : RawSpread (fun a (A : Choice s a) => A.out) where
  map {a _} A B f := (T a).cmp A (pull f B) ≫ direct f B
  id {a} A := by
    change (T a).cmp A A ≫ gen (a := A.out) (b := A.out) (𝟙 _) (.refl _) _ = _
    erw [(T a).refl, Category.id_comp, gen_id]
  comp A B C f g := by
    erw [Category.assoc, ← Category.assoc (direct f B), natural T f B (pull g C),
        Category.assoc _ _ (direct g C), direct_comp, ← Category.assoc, Table.trans]
    rfl
  vert _ B f h := by
    have := direct_vert f B h
    infer_instance

end

private theorem id_sq (a : X.model.Test) : pt a ≫ X.act (.refl _) = 𝟙 _ ≫ pt a := by
  rw [X.act_refl, Category.id_comp, Category.comp_id]

private theorem one (s : Map X Y) : Nonempty (TransportOne s) := by
  obtain ⟨p⟩ := (Placement.inhabited : Nonempty s.Plan)
  have inh a : Nonempty (Choice s a) := ⟨choice s a p⟩
  let T a := (table_exists s a).some
  obtain ⟨G, hg⟩ := (raw T).extend inh
  have rule {a b} (A : Choice s a) (B : Choice s b)
      (p m h n) (e : A.plan.thenPlace n = m.thenPlace B.plan) :
      G.map A B (gen p m h) = gen (a := A.out) (b := B.out) p n (A.square B h e) := by
    rw [hg]
    let f := rawGen a b p m h
    change (T a).cmp A (pull f B) ≫ direct f B = _
    rw [(T a).rule A (pull f B) n e]
    unfold direct
    erw [gen_comp]
    rfl
  refine ⟨{
    plan := p
    send := G.map
    base_send := ?_
    send_id := G.id
    send_comp := G.comp
    send_gen A B p m h n e := rule A B p m h n e
  }⟩
  -- Both sides as spreads; they agree on generators whenever choices
  -- form a commuting square. Apply the extensionality lemma.
  let F₁ : Spread (fun a (_ : Choice s a) => a.base) := {
    map A B f := baseMap (X := A.out) (Y := B.out) (G.map A B f)
    id A := by rw [G.id, baseMap_id]; rfl
    comp A B C f g := by
      rw [← G.comp A B, baseMap_comp]
      rfl
  }
  let F₂ : Spread (fun a (_ : Choice s a) => a.base) := {
    map _ _ f := baseMap f
    id _ := baseMap_id _
    comp _ _ _ f g := (baseMap_comp f g).symm
  }
  intro a b A B f
  have agree {a b} (A : Choice s a) (B : Choice s b)
      (p m h n) (e : A.plan.thenPlace n = m.thenPlace B.plan) :
      F₁.map A B (gen p m h) = F₂.map A B (gen p m h) := by
    change baseMap (G.map A B _) = baseMap (gen (a := a) (b := b) p m h)
    erw [rule A B p m h n e, base_gen, base_gen]
  refine F₁.compare F₂ inh ?_ ?_ a b A B f
  · intro a P step
    refine viaChoices P (fun A B m h => step A B ?_)
    rw [← gen_id a (id_sq a)]
    exact agree A B _ _ _ m h
  intro a b p m h B
  exact ⟨choice s a (m.thenPlace B.plan), agree _ _ _ _ _ (.refl _) rfl⟩

private theorem unit {s : Map X X} (T : TransportOne s) (e : s = X.refl)
    {a b} (f : a ⟶ b) :
    T.send (Choice.unit e a) (Choice.unit e b) f = f := by
  let F : Spread (fun a (_ : Unit) => (a : X.model.Test)) := {
    map {a b} _ _ := T.send (Choice.unit e a) (Choice.unit e b)
    id _ := T.send_id _
    comp _ _ _ := T.send_comp _ _ _
  }
  let G : Spread (fun a (_ : Unit) => (a : X.model.Test)) := {
    map _ _ f := f
    id _ := rfl
    comp _ _ _ _ _ := rfl
  }
  refine F.compare G (fun _ => inferInstance) (fun _ _ _ _ h _ => h) ?_ a b () () f
  intro a b p m h _
  refine ⟨(), ?_⟩
  have square : (Choice.unit e a).plan.thenPlace m = m.thenPlace (Choice.unit e b).plan :=
    Shadow.Place.ext (fun _ => rfl)
  exact T.send_gen _ _ p m h square

set_option backward.isDefEq.respectTransparency.types false in
private theorem compose {s : Map X Y} {t : Map Y Z} {u : Map X Z}
    (S : TransportOne s) (T : TransportOne t) (U : TransportOne u) (e : Comp s t u)
    (A : Choice s a) (B : Choice s b)
    (A' : Choice t A.out) (B' : Choice t B.out) (f : a ⟶ b) :
    U.send (.composite e A A') (.composite e B B') f =
      T.send A' B' (S.send A B f) := by
  let I a := (A : Choice s a) × Choice t A.out
  let F : Spread (fun a (i : I a) => i.2.out) := {
    map i j := U.send (.composite e i.1 i.2) (.composite e j.1 j.2)
    id i := U.send_id _
    comp _ _ _ := U.send_comp _ _ _
  }
  let G : Spread (fun a (i : I a) => i.2.out) := {
    map i j g := T.send i.2 j.2 (S.send i.1 j.1 g)
    id _ := by rw [S.send_id, T.send_id]
    comp _ _ _ _ _ := by rw [T.send_comp, S.send_comp]
  }
  have agree {a b} (A : Choice s a) (B : Choice s b)
      (A' : Choice t A.out) (B' : Choice t B.out) (p m h n k')
      (e₁ : A.plan.thenPlace n = m.thenPlace B.plan)
      (e₂ : A'.plan.thenPlace k' = n.thenPlace B'.plan) :
      F.map ⟨A,A'⟩ ⟨B,B'⟩ (gen p m h) = G.map ⟨A,A'⟩ ⟨B,B'⟩ (gen p m h) := by
    have e₃ : (Choice.composite e A A').plan.thenPlace k' =
        m.thenPlace (Choice.composite e B B').plan := by
      have r := congrArg (fun p => (A.plan.thenPlace p).adjust e.token) e₂
      exact r.trans (congrArg (fun p => (p.thenPlace B'.plan).adjust e.token) e₁)
    change U.send (.composite e A A') (.composite e B B') _ = T.send A' B' (S.send A B _)
    rw [U.send_gen _ _ _ _ _ e₃, S.send_gen _ _ _ _ _ e₁, T.send_gen _ _ _ _ _ e₂]
    rfl
  refine F.compare G (fun a => ⟨⟨S.place _, T.place _⟩⟩) ?_ ?_ a b ⟨A,A'⟩ ⟨B,B'⟩ f
  · intro a P step
    -- For the identity generator. Connect second choices over a fixed first choice;
    -- then connect first choices (making convenient second choices for each step).
    have tilt (A B : Choice s a) (A' : Choice t A.out) (B' : Choice t B.out) (n k')
        (e₁ : A.plan.thenPlace n = B.plan)
        (e₂ : A'.plan.thenPlace k' = n.thenPlace B'.plan) :
        P ⟨A, A'⟩ ↔ P ⟨B, B'⟩ := by
      apply step
      rw [← gen_id a (id_sq a)]
      exact agree A B A' B' _ _ _ n k' e₁ e₂
    have same (A : Choice s a) (A' A'') : P ⟨A, A'⟩ ↔ P ⟨A, A''⟩ := by
      have h := viaChoices (fun B' => P ⟨A, B'⟩)
        (fun b c k' => tilt A A b c (.refl _) k' rfl)
      exact ⟨fun h' => h _ h' _, fun h' => h _ h' _⟩
    have all := viaChoices (fun A => P ⟨A, T.place _⟩) (by
      intro A B n h
      let A' := choice t A.out (n.thenPlace (T.place B.out).plan)
      exact (same A _ A').trans (tilt A B A' (T.place _) n (.refl _) h rfl))
    exact fun ⟨A, A'⟩ h ⟨B, B'⟩ => (same B _ B').mp (all A ((same A A' _).mp h) B)
  · rintro a b p m h ⟨B,B'⟩
    let A := choice s a (m.thenPlace B.plan)
    let A' := choice t A.out B'.plan
    exact ⟨⟨A, A'⟩, agree A B A' B' _ _ _ (.refl _) (.refl _) rfl rfl⟩

end Build

/-- P2 record theorem: comparisons exist with coherent composition and
generator law. -/
public theorem transport_nonempty (k : Type) [CommRing k] (κ : Cardinal.{0}) :
    Nonempty (Transport k κ) :=
  ⟨{
    one s := (Build.one s).some
    unit e := Build.unit _ e
    compose e := Build.compose _ _ _ e
  }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
