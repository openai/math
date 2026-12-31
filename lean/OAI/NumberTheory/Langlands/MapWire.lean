module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Action of a predicate homomorphism on wire arrows

Given two additive functors `F : AF C D`, `G : AF C E` with abelian targets,
a homomorphism `m : F.pp.Hom G.pp` acts on arrows between images (`m.mapWire`).
We characterize by transport of graphs and verify functoriality directly by
relations calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

universe u
variable {C D E : Ac.{u}} [Abel D] [Abel E] {W X Y Z : C}

namespace AF

variable (F : AF C D)

/-- The predicate `f(u) = v`. -/
def eqSb (f : Mor (F X) (F Y)) (u : Mor W X) (v : Mor W Y) : Sb (F W) :=
  (F.map (lift u v)).pull (F.graphSb f)

@[simp] theorem mem_eqSb (f : Mor (F X) (F Y)) (u : Mor W X) (v : Mor W Y) (w : El (F W)) :
    w ∈ F.eqSb f u v ↔ f (F.map u w) = F.map v w := by
  rw [eqSb, Mor.mem_pull, map_lift_apply, pair_mem_graphSb]

theorem push_via_graph (f : Mor (F X) (F Y)) (p : Sb (F X)) :
    f.push p = (F.map snd).push (F.graphSb f ⊓ (F.map fst).pull p) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨F.pair x (f x), by simp [hx], by simp⟩
  · rintro ⟨w, ⟨hg, hw⟩, rfl⟩
    exact ⟨(F.map fst).act w, hw, hg⟩

theorem pull_via_graph (f : Mor (F X) (F Y)) (p : Sb (F Y)) :
    f.pull p = (F.map fst).push (F.graphSb f ⊓ (F.map snd).pull p) := by
  ext x
  rw [Mor.mem_pull]
  constructor
  · intro h
    exact ⟨F.pair x (f x), by simp [h], by simp⟩
  · rintro ⟨w, ⟨hg, hw⟩, rfl⟩
    rw [F.mem_graphSb] at hg
    rw [hg]
    exact hw

end AF

namespace RawPP.Hom

variable {F : AF C D} {G : AF C E} (m : F.pp.Hom G.pp)

/-! Typed wrapper for convenience (avoid the `.pred` boundary). -/

def wireSb (p : Sb (F X)) : Sb (G X) := m p

@[simp] theorem wireSb_top : m.wireSb (⊤ : Sb (F X)) = ⊤ := m.app_top
@[simp] theorem wireSb_bot : m.wireSb (⊥ : Sb (F X)) = ⊥ := m.app_bot
@[simp] theorem wireSb_inf (p q : Sb (F X)) : m.wireSb (p ⊓ q) = m.wireSb p ⊓ m.wireSb q :=
  m.app_inf p q
@[simp] theorem wireSb_sup (p q : Sb (F X)) : m.wireSb (p ⊔ q) = m.wireSb p ⊔ m.wireSb q :=
  m.app_sup p q

theorem wireSb_mono : Monotone (m.wireSb (X := X)) := fun _ _ h =>
  inf_eq_left.mp (by rw [← wireSb_inf, inf_eq_left.mpr h])

theorem wireSb_map_push (f : Mor X Y) (p : Sb (F X)) :
    m.wireSb ((F.map f).push p) = (G.map f).push (m.wireSb p) :=
  m.app_map f p

theorem wireSb_map_pull (f : Mor X Y) (p : Sb (F Y)) :
    m.wireSb ((F.map f).pull p) = (G.map f).pull (m.wireSb p) :=
  m.app_pre f p

theorem wireSb_prod (p : Sb (F X)) (q : Sb (F Y)) :
    m.wireSb (F.prodSb p q) = G.prodSb (m.wireSb p) (m.wireSb q) := by
  unfold AF.prodSb
  rw [wireSb_inf, wireSb_map_pull, wireSb_map_pull]

theorem exists_mapWire (f : Mor (F X) (F Y)) :
    ∃ g, G.graphSb g = m.wireSb (F.graphSb f) := by
  apply G.of_complement
  · simpa only [wireSb_inf, wireSb_prod, wireSb_top, wireSb_bot] using
      congrArg m.wireSb (F.graphSb_inf f)
  · simpa only [wireSb_sup, wireSb_prod, wireSb_top, wireSb_bot] using
      congrArg m.wireSb (F.graphSb_sup f)

/-- Transport via the predicate homomorphism on graphs. -/
def mapWire (f : Mor (F X) (F Y)) : Mor (G X) (G Y) :=
  (m.exists_mapWire f).choose

theorem wireSb_graph (f : Mor (F X) (F Y)) :
    m.wireSb (F.graphSb f) = G.graphSb (m.mapWire f) :=
  (m.exists_mapWire f).choose_spec.symm

theorem wireSb_eq (f : Mor (F X) (F Y)) (u : Mor W X) (v : Mor W Y) :
    m.wireSb (F.eqSb f u v) = G.eqSb (m.mapWire f) u v := by
  unfold AF.eqSb
  rw [wireSb_map_pull, wireSb_graph]

theorem mapWire_map (f : Mor X Y) : m.mapWire (F.map f) = G.map f := by
  have h : F.eqSb (F.map f) (aid X) f = ⊤ := top_unique fun w _ => by simp
  have h' := congrArg m.wireSb h
  rw [wireSb_eq, wireSb_top] at h'
  refine Mor.ext fun x => ?_
  have : x ∈ G.eqSb (m.mapWire (F.map f)) (aid X) f := h'.symm ▸ Sb.mem_top x
  simpa using this

@[simp] theorem mapWire_aid (X : C) : m.mapWire (aid (F X)) = aid (G X) := by
  simpa using m.mapWire_map (aid X)

theorem mapWire_seq (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    m.mapWire (f ≫ₐ g) = m.mapWire f ≫ₐ m.mapWire g := by
  have h :
      F.eqSb f (fst : Mor (bip X (bip Y Z)) _) (snd ≫ₐ fst) ⊓
        F.eqSb g (snd ≫ₐ fst) (snd ≫ₐ snd) ≤
      F.eqSb (f ≫ₐ g) fst (snd ≫ₐ snd) := by
    intro w hw
    rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at hw
    rw [AF.mem_eqSb, Mor.seq_apply, hw.1, hw.2]
  have h' := m.wireSb_mono h
  rw [wireSb_inf, wireSb_eq, wireSb_eq, wireSb_eq] at h'
  refine Mor.ext fun x => ?_
  let y := m.mapWire f x
  let z := m.mapWire g y
  let w := G.pair x (G.pair y z)
  have : w ∈ G.eqSb (m.mapWire (f ≫ₐ g)) fst (snd ≫ₐ snd) :=
    h' (by simp [w, z, y])
  simpa [w, z, y] using this

theorem mapWire_add (f g : Mor (F X) (F Y)) :
    m.mapWire (f + g) = m.mapWire f + m.mapWire g := by
  have h :
      F.eqSb f (fst : Mor (bip X (bip Y Y)) _) (snd ≫ₐ fst) ⊓
        F.eqSb g fst (snd ≫ₐ snd) ≤
      F.eqSb (f + g) fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)) := by
    intro w hw
    rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at hw
    rw [AF.mem_eqSb, Mor.add_apply, hw.1, hw.2, F.map_add, Mor.add_apply]
  have h' := m.wireSb_mono h
  rw [wireSb_inf, wireSb_eq, wireSb_eq, wireSb_eq] at h'
  refine Mor.ext fun x => ?_
  let w := G.pair x (G.pair (m.mapWire f x) (m.mapWire g x))
  have : w ∈ G.eqSb (m.mapWire (f + g)) fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)) :=
    h' (by simp [w])
  simpa [w] using this

theorem wireSb_push (f : Mor (F X) (F Y)) (p : Sb (F X)) :
    m.wireSb (f.push p) = (m.mapWire f).push (m.wireSb p) := by
  rw [F.push_via_graph, wireSb_map_push, wireSb_inf, wireSb_graph,
    wireSb_map_pull, ← G.push_via_graph]

theorem wireSb_pull (f : Mor (F X) (F Y)) (p : Sb (F Y)) :
    m.wireSb (f.pull p) = (m.mapWire f).pull (m.wireSb p) := by
  rw [F.pull_via_graph, wireSb_map_push, wireSb_inf, wireSb_graph,
    wireSb_map_pull, ← G.pull_via_graph]

end RawPP.Hom

theorem AT.natural_of_graph {F G : AF C D} (t : AT F G)
    {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}
    (h : (t.app (bip X Y)).push (F.graphSb f) ≤ G.graphSb g) :
    f ≫ₐ t.app Y = t.app X ≫ₐ g := by
  refine Mor.ext fun x => ?_
  have h' : t.app (bip X Y) (F.pair x (f x)) ∈ G.graphSb g :=
    h ⟨_, by simp, rfl⟩
  rw [AF.mem_graphSb, ← Mor.seq_apply (t.app _), ← t.natural, Mor.seq_apply, F.fst_pair,
    ← Mor.seq_apply (t.app (bip X Y)), ← t.natural, Mor.seq_apply, F.snd_pair] at h'
  rw [Mor.seq_apply, Mor.seq_apply]
  exact h'.symm

variable {B : Ac.{u}} {U V : B}

theorem AF.seq_graphSb (F : AF C D) (L : AF B C) (f : Mor (F (L U)) (F (L V))) :
    (L.seq F).graphSb f = F.eqSb f (L.map fst) (L.map snd) := by
  ext w
  rw [AF.mem_graphSb, AF.mem_eqSb]
  rfl

theorem RawPP.Hom.wireSb_graph_seq {F : AF C D} {G : AF C E}
    (m : F.pp.Hom G.pp) (L : AF B C) (f : Mor (F (L U)) (F (L V))) :
    m.wireSb (X := L (bip U V)) ((L.seq F).graphSb f) =
      (L.seq G).graphSb (m.mapWire f) := by
  rw [AF.seq_graphSb, wireSb_eq, AF.seq_graphSb]

end OAI.NumberTheory.Langlands
