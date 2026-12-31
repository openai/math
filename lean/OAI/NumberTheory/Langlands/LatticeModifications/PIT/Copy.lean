module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Replicate
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-!
# Cloning capsule grids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter
open scoped Ac

section
variable {N : Ac.{0}} [Tensor N] {r r' : Graded N Grade}

abbrev Dye (r r' : Graded N Grade) := ∀ g, Mor (r.v g) (r'.v g)

def Dye.spark (f : Dye r r') {A} (v : r.Mover A) : r'.Mover A :=
  ⟨v.carrier, v.val ≫ₐ f _ ⊗ₐ aid _⟩

def Capsule.dye {n β} (c : Capsule r n β) (f : Dye r r') : Capsule r' n β :=
  { c with spark := fun j d => f.spark (c.spark j d) }

end

namespace Forge
variable {I : Type} {M : Machine I} {R : M.Revision}

abbrev Revision (p : Forge M) (R : M.Revision) :=
  ∀ i, ℕ → p.net.mode i → ButtonPass (R i)

@[instance_reducible]
def revise (p : Forge M) (q : p.Revision R) : Forge (M.revise R) where
  n := p.n
  x := p.x
  mark := p.mark
  net := ⟨p.net.mode, p.net.select⟩
  allow := q

/-- Capsule horizontal transfer criterion; no mask reindexing needed here. -/
structure Paints (w : Wharf M) (v : Wharf (M.revise R)) (f : ∀ i, Dye (M.R i) (R i))
    (p : Forge M) (q : p.Revision R) : Prop where
  filter : w.st.U = v.st.U
  kit : ∀ᶠ i in w.st.U.f, w.st.K i ≤ v.st.K i
  face : w.st.F ⊆ v.st.F
  slots : p.mark ≠ none → w.st.F.slots = v.st.F.slots
  roles : ∀ᶠ i in w.st.U.f, w.roles i ⊆ v.roles i
  valid : ∀ᶠ i in w.st.U.f, ∀ k d A,
    Chip p.x p.mark (w.st.K i) w.st.F A k A →
      ∀ a : (M.R i).Mover A, p.Valid w.guard i k d a →
        (p.revise q).Valid v.guard i k d ((f i).spark a)


lemma Chip.enlarge {K L : Kit} {F G : Face} {x mark E k A}
    (h : Chip x mark K F E k A) (z : K ≤ L) (u : F ⊆ G) (v : mark ≠ none → F.slots = G.slots) :
    Chip x mark L G E k A := by
  refine ⟨h.inside,h.legal.trans z.1,h.fits.enlarge u,h.plain,h.width,h.steps,?_, h.cell⟩
  intro b e
  obtain ⟨m, hm, mf, t, s⟩ := h.batch e
  refine ⟨m, ⟨hm.subset, ?_⟩, ⟨mf.1.trans (v (by simp [e])), mf.2.1, mf.2.2.enlarge u⟩, t, s⟩
  intro a ha c hc
  have q := hm.before a ha c hc
  unfold Kit.score at q ⊢
  rwa [z.2 a (h.legal (Finset.mem_sdiff.mp ha).1),
    z.2 c (h.legal (hm.subset hc))] at q

variable {w : Wharf M} {v : Wharf (M.revise R)} {p : Forge M} {q : p.Revision R}
  {f : ∀ i, Dye (M.R i) (R i)}

theorem Paints.ready (h : p.Paints w v f q) {x : p.Box}
    (hx : p.Ready w.st w.guard w.roles x) :
    (p.revise q).Ready v.st v.guard v.roles (fun i => (x i).dye (f i)) := by
  constructor <;> rw [← h.filter]
  · exact hx.usage.enlarge h.kit h.face h.roles
  · exact hx.grows
  filter_upwards [hx.loaded, h.kit, h.valid] with i z k apply
  refine ⟨fun j => (z.chip j).enlarge k h.face h.slots, z.disj, ?_, z.anchor, z.anchor_disj,
    z.balance, z.aux⟩
  exact fun j d => apply _ _ _ {(z.chip j) with inside := fun _ hj => hj} _ (z.spark j d)

end Forge

def paste {N : Ac.{0}} (X Y : N) : Mor X Y := by
  classical
  exact if h : X = Y then h ▸ aid X else 0

section
variable {N : Ac.{0}} [Tensor N] {r r' : Graded N Grade}

def pasteDye (r r' : Graded N Grade) : Dye r r' :=
  fun _ => paste _ _

lemma paste_arrow (g : Grade) (h : r.v g = r'.v g) :
    ArrowEq (aid (r.v g)) (pasteDye r r' g) := by
  unfold pasteDye
  generalize r.v g = X, r'.v g = Y at *
  subst Y
  unfold paste
  rw [dite_eq_left rfl]
  exact .rfl

lemma paste_spark {A} (v : r.Mover A) (h : r.v (deg A) = r'.v (deg A)) :
    ArrowEq v.val ((pasteDye r r').spark v).val := by
  change ArrowEq _ (v.val ≫ₐ paste _ _ ⊗ₐ aid _)
  revert v
  unfold Graded.Mover
  generalize r.v (deg A) = X, r'.v (deg A) = Y at *
  subst Y; intro v; unfold paste
  rw [dite_eq_left rfl]
  change ArrowEq _ (_ ≫ₐ aid _ ⊗ₐ aid _)
  rw [tMap_aid, Mor.seq_aid]
  exact .rfl

theorem spark_unique {A} {u v : r.Mover A}
    (h : ArrowEq u.val v.val) : u = v := by
  obtain ⟨X,f⟩ := u; obtain ⟨Y,g⟩ := v
  have : X = Y := h.src
  subst Y
  have : f = g := h.eq
  subst g
  rfl
end

variable {I : Type} {M : Machine I} {R : M.Revision}

namespace Forge

lemma paste_car {i A} (v : (M.R i).Mover A) (h : (M.R i).v (deg A) = (R i).v (deg A)) :
    (toCar i v).Twin
      (toCar (M := M.revise R) i ((pasteDye (M.R i) (R i)).spark v)) := by
  refine ⟨h,?_⟩
  change ArrowEq ((M.bench i).F.map (v.val ≫ₐ (tBraid ..).hom)) ((M.bench i).F.map
    ((v.val ≫ₐ paste _ ((R i).v (deg A)) ⊗ₐ aid _) ≫ₐ (tBraid ..).hom))
  revert v
  unfold Graded.Mover
  generalize (M.R i).v (deg A) = X, (R i).v (deg A) = Y at *
  subst Y; intro v; unfold paste
  rw [dite_eq_left rfl]
  simpa [tMap_aid] using ArrowEq.rfl (f := (M.bench i).F.map (v.val ≫ₐ (tBraid ..).hom))

variable {w : Wharf M} {v : Wharf (M.revise R)} {p : Forge M} {q : p.Revision R}

/-- Horizontal reprinting criterion (on chips only). -/
def Prints (p : Forge M) (s : Station I) (q : p.Revision R) :=
  ∀ᶠ i in s.U.f, ∀ k d A, Chip p.x p.mark (s.K i) s.F A k A →
    ∀ a, p.allow i k d A a → ∃ b, ArrowEq a.val b.val ∧ q i k d A b

abbrev fence (w : Wharf M) : Hedge M :=
  ⟨w.st,w.roles,w.region,w.guard⟩

theorem Prints.paints (P : p.Prints w.st q) (inc : (fence w).Includes (fence v))
    (slots : p.mark ≠ none → w.st.F.slots = v.st.F.slots) :
    p.Paints w v (fun i => pasteDye (M.R i) (R i)) q := by
  refine ⟨inc.filter,inc.kit,inc.face,slots,inc.roles,?_⟩
  filter_upwards [P, inc.covers, inc.guard] with i P c g
  intro k d A chip a h
  have r := Housed.deg chip.legal
  refine ⟨h.1, ?_, ?_⟩
  · rw [← (paste_car a (c.obj r)).clone_eq]
    exact g r _ h.2.1
  · obtain ⟨b,e,hb⟩ := P k d A chip a h.2.2
    rw [spark_unique ((paste_spark a (c.obj r)).symm.trans e)]
    exact hb

end Forge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
