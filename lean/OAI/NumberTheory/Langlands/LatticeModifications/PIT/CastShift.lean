module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Clearing trials along a stair

Use a single stair for a family of trials. Thus the preview request can
be made at every cash displacement. Include readiness for *other*
displacements, such as a diagonal choice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {a : Stair M} {w : Entry I D}

/-- The further entry is seen, also when trial sum has reached label
zero and needn't stay live. -/
theorem Stair.Ready.sees {p : Sheet M.N D}
    (h : a.Ready e.st e.roles p.box.use) (b : e.Basic) (g : a.Cash e.st w)
    {t : Entry I D} (s : e.st.F.supports t.width)
    (v : e.head.Live (w+t) ∨ e.head.lab (w+t) = 0)
    (hp : e.loom.OK p ∧ positiveGap e.head t p.tag) :
    (a.sample w).Sees e p := by
  refine ⟨hp.1, h.start _ g, ?_⟩
  have k := b.heading
  have u := hp.1.approaches.supports
  change e.head.Live (w+p.tag)
  have pos : e.head.cone.Pos (Lab.qr (e.head.lab (p.tag - t))) := by
    rw [k.lab_sub]; exact hp.2
  rcases v with l | z
  · rw [← add_sub_cancel t p.tag, ← add_assoc]
    apply k.live_add l
    exact k.live_of_pos (u.sub s) pos
  · apply k.live_of_pos (g.1.supports.add u)
    change e.head.cone.Pos (Lab.qr (e.head.lab (w+p.tag)))
    rw [← add_sub_cancel t p.tag,← add_assoc,k.lab_add,z,zero_add]
    exact pos

private abbrev Used (e : Edict M D ι) := Usage e.st.U e.st.K e.st.F e.roles

variable {A B : I → Tokens}

omit [AddCommGroup D] in
private theorem condense_many {J : Type} [Finite J] {t : J → I → Tokens}
    (h : Used e A) (k : ∀ j, Used e (t j)) :
    ∃ B, Used e B ∧ ∀ a : Stair M, a.Ready e.st e.roles B →
      a.Ready e.st e.roles A ∧ ∀ j, a.Ready e.st e.roles (t j) := by
  classical
  let := Fintype.ofFinite J
  suffices step : ∀ s : Finset J, ∃ B, Used e B ∧ ∀ a : Stair M, a.Ready e.st e.roles B →
      a.Ready e.st e.roles A ∧ ∀ j ∈ s, a.Ready e.st e.roles (t j) by
    simpa using step Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_,h,fun _ r => ⟨r,by simp⟩⟩
  | @insert j s _ ih =>
    obtain ⟨_,v,g⟩ := ih
    refine ⟨_,v.union (k j),fun a r => ?_⟩
    obtain ⟨r₁,r₂⟩ := g a (r.mono (.of_forall fun _ => Finset.subset_union_left))
    refine ⟨r₁,?_⟩
    intro j' h'
    rcases Finset.mem_insert.mp h' with rfl|d
    · exact r.mono (.of_forall fun _ => Finset.subset_union_right)
    · exact r₂ j' d

namespace Challenge

variable {t : Term I D} {c : Challenge M t}

/-- Stair availability for trial vertices. -/
structure Hosted (c : Challenge M t) (e : Edict M D ι) (a : Stair M) : Prop where
  start : a.Ready e.st e.roles (t.sheet M).box.use
  port (j) : a.Ready e.st e.roles (c.port j).box.use
  dest (k) : a.Ready e.st e.roles (c.dest k).box.use

theorem Hosted.place (h : c.Hosted e a) (b : e.Basic) (v : c.Valid e)
    (g : a.Cash e.st w) (k : e.head.Live (w+t.tag)) :
    c.Placed e (a.sample w) where
  ready := h.start.trial _ g
  start := ⟨v.start.inLoom,h.start.start _ g,k⟩
  port j := (h.port j).sees b g v.start.approaches.supports (.inl k) (v.port j)
  dest j := (h.dest j).sees b g v.start.approaches.supports (.inl k) (v.dest j)

theorem Valid.host (v : c.Valid e) (b : e.Basic)
    (h : Usage e.st.U e.st.K e.st.F e.roles A) :
    ∃ a : Stair M, a.Ready e.st e.roles A ∧ c.Hosted e a := by
  have u := h.union v.start.inLoom.usage
  obtain ⟨_,u₁,c₁⟩ := condense_many (e := e) u (fun j => (v.port j).1.usage)
  obtain ⟨_,u₂,c₂⟩ := condense_many u₁ (fun j => (v.dest j).1.usage)
  obtain ⟨a,r⟩ := b.stair u₂
  obtain ⟨r,d⟩ := c₂ a r
  obtain ⟨r,p⟩ := c₁ a r
  exact ⟨a, r.mono (.of_forall fun _ => Finset.subset_union_left),
    r.mono (.of_forall fun _ => Finset.subset_union_right), p,d⟩

structure Next.Housed (f : Next c) (e : Edict M D ι) (a : Stair M) : Prop where
  hosted : c.Hosted e a
  dest (j) : a.Ready e.st e.roles (f.dest j).box.use

theorem Next.Housed.situate {f : Next c} (h : f.Housed e a) (b : e.Basic)
    (v : c.Valid e) (v' : f.OK e)
    (g : a.Cash e.st w) (k : e.head.Live (w+t.tag)) :
    f.Situated e (a.sample w) :=
  ⟨h.hosted.place b v g k, fun j =>
    (h.dest j).sees b g v.start.approaches.supports (.inl k) (v'.dest j)⟩

theorem Valid.house {f : Next c} (v : c.Valid e) (b : e.Basic)
    (v' : f.OK e) (h : Usage e.st.U e.st.K e.st.F e.roles A) :
    ∃ a : Stair M, a.Ready e.st e.roles A ∧ f.Housed e a := by
  obtain ⟨_,u,k⟩ := condense_many (e := e) h (fun j => (v'.dest j).1.usage)
  obtain ⟨a,r,p⟩ := v.host b u
  obtain ⟨r,g⟩ := k a r
  exact ⟨a,r,p,g⟩

variable {d : Shifts I D} {g : Crew M D}

theorem Passes.stair (h : c.Passes e d g) (b : e.Basic) (v : c.Valid e)
    (u : Usage e.st.U e.st.K e.st.F e.roles A) :
    ∃ a : Stair M, a.Ready e.st e.roles A ∧ c.Hosted e a ∧
      ∀ᶠ n in atTop, a.Cash e.st (d t.tag n) →
        ∀ r, g r → c.Solved r (a.sample (d t.tag n)).ctx := by
  obtain ⟨_,m,h⟩ := h
  obtain ⟨a,r,p⟩ := v.host b (u.union m)
  refine ⟨a,r.mono (.of_forall fun _ => Finset.subset_union_left),p,?_⟩
  filter_upwards [h] with n h k
  exact h _ ((r.trial _ k).context) rfl
    ((r.start _ k).mono (.of_forall fun _ => Finset.subset_union_right))

theorem PassesPlus.stair (h : c.PassesPlus e d g) (b : e.Basic) (v : c.Valid e)
    (u : Usage e.st.U e.st.K e.st.F e.roles A) :
    ∃ (f : Next c) (_ : f.OK e) (a : Stair M),
      a.Ready e.st e.roles A ∧ f.Housed e a ∧
      ∀ᶠ n in atTop, a.Cash e.st (d t.tag n) →
        let x := (a.sample (d t.tag n)).ctx
        ∀ r, g r → c.Solved r x ∧ f.Exact r x := by
  obtain ⟨f,w,_,m,h⟩ := h
  obtain ⟨a,r,p⟩ := v.house b w (u.union m)
  refine ⟨f,w,a,r.mono (.of_forall fun _ => Finset.subset_union_left),p,?_⟩
  filter_upwards [h] with n h k
  exact h _ ((r.trial _ k).context) rfl
    ((r.start _ k).mono (.of_forall fun _ => Finset.subset_union_right))

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
