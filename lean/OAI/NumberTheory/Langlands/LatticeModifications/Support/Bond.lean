module

public import OAI.NumberTheory.Langlands.AG.Gr.FreeRep
public import OAI.NumberTheory.Langlands.AG.Higher.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Stride

/-!
# Quotient charts on rational points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {A G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

variable {Q : Gr.FreeRep G} {a : Play G X} {r : Stride ⊤ N A}

/-- Presenting the rational associated bundle. -/
structure Bond (a : Play G X) (Q : Gr.FreeRep G) (Y : Space k) where
  put : Q.U.BasePts → X.BasePts → Y.BasePts
  reg : Pol (X := Q.U ×ₛ X) Set.univ (fun z => put z.1 z.2)
  injective (u) : Function.Injective (put u)
  equiv (g u x) : put (Q.a.act g u) (a.act g x) = put u x
  kernel {u v x y} : put u x = put v y → ∃ g : G.BasePts, Q.a.act g u = v
  rep (y : Y.BasePts) : ∃ V, IsOpen V ∧ y ∈ V ∧ ∃ f h, Pol V f ∧ Pol V h ∧
    ∀ y ∈ V, put (f y) (h y) = y
  reflect {T : Space k} (v : Set T.BasePts) (f h) : Pol v f →
    Pol v (fun t => put (f t) (h t)) → Pol v h

/-- Associated bundle of quotient group: minimal data. -/
structure Tone (r : Stride ⊤ N A) (Q : Gr.FreeRep G) where
  J : Type
  [finite : Finite J]
  P : Space k
  [qp : QP P]
  send : Q.U.BasePts → A.BasePts → P.BasePts
  reg : Pol (X := Q.U ×ₛ A) Set.univ (fun z => send z.1 z.2)
  injective (u) : Function.Injective (send u)
  equiv (g u x) : send (Q.a.act g u) (r.tr g x) = send u x
  kernel {u v x y} : send u x = send v y → ∃ g : G.BasePts, Q.a.act g u = v
  mark : Q.U ⟶ P
  mark_eq (u) : ptFn mark u = send u (r.q 1)
  hut : Hut mark J

attribute [instance] Tone.finite Tone.qp

namespace Bond

variable (b : Bond a Q Y)

def field (s : Set X.BasePts) : Set Y.BasePts :=
  {y | ∃ u x, x ∈ s ∧ b.put u x = y}

lemma onto (y) : ∃ u x, b.put u x = y := by
  obtain ⟨_, _, hy, _, _, _, _, e⟩ := b.rep y
  exact ⟨_, _, e _ hy⟩

lemma mem (st : a.Stays ⊤ s) (u x) :
    b.put u x ∈ b.field s ↔ x ∈ s := by
  refine ⟨?_, fun h => ⟨_, _, h, rfl⟩⟩
  rintro ⟨v, y, h, e⟩
  obtain ⟨g, rfl⟩ := b.kernel e
  rw [← b.equiv g v y] at e
  rw [← b.injective _ e]
  exact st _ trivial h

lemma mono (h : s ⊆ t) : b.field s ⊆ b.field t :=
  fun _ ⟨u, x, k, e⟩ => ⟨u, x, h k, e⟩

lemma field_empty : b.field ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem (by rintro _ ⟨_, _, h, _⟩; exact h)

lemma inter (st : a.Stays ⊤ s) :
    b.field (s ∩ t) = b.field s ∩ b.field t := by
  refine Set.Subset.antisymm (Set.subset_inter (b.mono Set.inter_subset_left)
    (b.mono Set.inter_subset_right)) ?_
  rintro _ ⟨h, u, x, k, rfl⟩
  exact ⟨_, _, ⟨(b.mem st u x).mp h, k⟩, rfl⟩

lemma compl (st : a.Stays ⊤ s) : b.field sᶜ = (b.field s)ᶜ := by
  ext y
  obtain ⟨u, x, rfl⟩ := b.onto y
  rw [b.mem st.compl]
  exact not_congr (b.mem st _ _).symm

lemma diff (st : a.Stays ⊤ s) (tt : a.Stays ⊤ t) :
    b.field (s \ t) = b.field s \ b.field t := by
  rw [Set.sdiff_eq, b.inter st, b.compl tt]
  rfl

section

variable [BM (Space k)] [Fog k] [Good Y]

lemma closed (st : a.Stays ⊤ s) (c : IsClosed s) : IsClosed (b.field s) := by
  change IsClosed {y | y ∈ b.field s}
  refine Shut.closed (Shut.glue ?_)
  intro y _
  obtain ⟨V, o, hy, f, h, _, p, e⟩ := b.rep y
  refine ⟨V, o, hy, ?_⟩
  rw [Set.univ_inter]
  have u := (Shut.of Set.univ c).pre (p.cont o.isLocallyClosed) (fun _ _ => trivial)
  exact u.congr fun y k => (b.mem st (f y) _).symm.trans
    (by rw [e y k])

lemma lc [Good X] (st : a.Stays ⊤ s) (c : IsLocallyClosed s) :
    IsLocallyClosed (b.field s) := by
  have t : a.Stays ⊤ (closure s \ s) := st.closure.inter st.compl
  rw [show s = closure s \ (closure s \ s) by
        ext x
        exact ⟨fun h => ⟨subset_closure h, fun k => k.2 h⟩,
          fun h => by_contra fun n => h.2 ⟨h.1, n⟩⟩, b.diff st.closure t]
  exact (b.closed st.closure isClosed_closure).isLocallyClosed.inter
    (b.closed t (isOpen_compl_iff.mp c.isOpen_coborder)).isOpen_compl.isLocallyClosed

end

variable (d : Tone r Q)

/-- Associated family of a slice. -/
def tune (t : Set X.BasePts) (y : Y.BasePts) : Set d.P.BasePts :=
  {p | ∃ u x z, b.put u x = y ∧ z ∈ r.solutions a t x ∧ d.send u z = p}

lemma tuned (tt : a.Stays N t) (u x) :
    b.tune d t (b.put u x) = d.send u '' r.solutions a t x := by
  ext p
  constructor
  · rintro ⟨v, y, z, e, m, rfl⟩
    obtain ⟨g, rfl⟩ := b.kernel e
    rw [← b.equiv g v y] at e
    obtain rfl := b.injective _ e
    exact ⟨_, (r.transport a tt (show g ∈ (⊤ : Subgroup G.BasePts) from trivial)
      y).mapsTo m, d.equiv ..⟩
  · rintro ⟨z, m, rfl⟩
    exact ⟨u, x, z, rfl, m, rfl⟩

lemma tuned_mark (tt : a.Stays N t) (u y) :
    ptFn d.mark u ∈ b.tune d t y ↔ ∃ x ∈ t, b.put u x = y := by
  rw [d.mark_eq]
  constructor
  · rintro ⟨v, x, z, rfl, m, e⟩
    obtain ⟨g, rfl⟩ := d.kernel e
    refine ⟨_, (r.contains a tt _).mp ?_, b.equiv g v x⟩
    have e' := d.injective _ ((d.equiv g v z).trans e)
    rw [← e']
    exact (r.tr_key a tt (g := g) trivial x z).mpr m
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, _, _, rfl, (r.contains a tt x).mpr hx, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Bond
