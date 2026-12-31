module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion

/-! # Following moves in time -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

@[ext] structure Move (B : Battalion S σ) (i j : B.I) where
  ref : (B.q i).Refine (B.q j)
  mem : ref ∈ B.moves i j

variable {B : Battalion S σ} {i j k l : B.I} [B.Rich]

section Rich
variable (B)

lemma healthy (i) : (B.q i).Healthy := Rich.healthy ..
lemma regular : B.Regular := Rich.toRegular
lemma sees (i) : (B.q i).M.Sees := B.regular.sees i
lemma floor (i) : (B.q i).M.special.gd.Floor := Rich.floor ..

end Rich

namespace Move

def id (i : B.I) : B.Move i i := ⟨.id _, B.regular.id i⟩
def comp (g : B.Move j k) (f : B.Move i j) : B.Move i k :=
  ⟨g.ref.comp f.ref,B.regular.comp g.mem f.mem⟩

variable (g : B.Move j k) (f : B.Move i j)

@[simp] lemma id_comp : (id j).comp f = f := rfl
@[simp] lemma comp_id : f.comp (id i) = f := rfl
lemma assoc (h : B.Move k l) : (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma nice : f.ref.Nice := B.regular.nice f.mem

variable [Finite σ]

lemma good : f.ref.toMap.Good := f.nice.good (B.sees j)

def hom := f.good.deskHom (B.healthy j)

lemma id_hom : (id i).hom = .id _ := Map.deskHom_id (B.healthy i)

lemma comp_hom : (g.comp f).hom = g.hom.comp f.hom :=
  g.good.deskHom_comp f.good (B.healthy j) (B.healthy k)

abbrev depth := f.hom.depth
abbrev poly := f.hom.poly
abbrev vec := f.hom.route.vec
abbrev script := f.hom.script

@[simp] lemma id_depth (d) : (id i).depth d = d := by rw [depth,id_hom]; rfl

@[simp] lemma id_poly (x) : (id i).poly x = x := by simp [poly,id_hom]

@[simp] lemma id_vec (x) : (id i).vec x = x := by rw [vec,id_hom]; rfl

@[simp] lemma id_script (x) : (id i).script x = x := by simp [script,id_hom]

lemma comp_depth (d) : (g.comp f).depth d = g.depth (f.depth d) := by rw [depth,comp_hom]; rfl

lemma comp_poly (x) : (g.comp f).poly x = g.poly (f.poly x) := by
  rw [poly,comp_hom]; exact Desk.Hom.poly_comp ..

lemma comp_vec (x) : (g.comp f).vec x = g.vec (f.vec x) := by rw [vec,comp_hom]; rfl

lemma comp_script (x) : (g.comp f).script x = g.script (f.script x) := by
  rw [script,comp_hom]; exact Desk.Hom.script_comp ..

end Move

/-- A property holds at all times in an open dense collection of futures. -/
def Later (i : B.I) (p : ∀ j, B.Move i j → Prop) : Prop :=
  ∀ ⦃j⦄ (f : B.Move i j), ∃ k, ∃ g : B.Move j k,
    ∀ ⦃l⦄ (h : B.Move k l), p l (h.comp (g.comp f))

namespace Later

variable {p q : ∀ j, B.Move i j → Prop}

lemma always (h : ∀ j f, p j f) : Later i p :=
  fun j _ => ⟨j,.id _, fun _ _ => h _ _⟩

lemma mono (hp : Later i p) (h : ∀ j f, p j f → q j f) : Later i q := by
  intro j f
  obtain ⟨k,g,r⟩ := hp f
  exact ⟨k,g,fun _ a => h _ _ (r a)⟩

lemma some (hp : Later i p) : ∃ j f, p j f := by
  obtain ⟨k,g,r⟩ := hp (.id _)
  exact ⟨k,g,r (.id _)⟩

lemma move (hp : Later i p) (f : B.Move i j) :
    Later j (fun _ g => p _ (g.comp f)) :=
  fun _ g => hp (g.comp f)

lemma and (hp : Later i p) (hq : Later i q) :
    Later i (fun _ f => p _ f ∧ q _ f) := by
  intro j f
  obtain ⟨k,g,r⟩ := hp f
  obtain ⟨l,h,s⟩ := hq (g.comp f)
  exact ⟨l,h.comp g,fun _ a => ⟨r (a.comp h), s a⟩⟩

lemma bind (hp : Later i p)
    (h : ∀ j f, p j f → Later j (fun _ g => q _ (g.comp f))) : Later i q := by
  intro j f
  obtain ⟨k,g,r⟩ := hp f
  obtain ⟨l,g',s⟩ := h k (g.comp f) (r (.id _)) (.id _)
  exact ⟨l,g'.comp g,s⟩


lemma dense
    (h : ∀ j (f : B.Move i j), ∃ k, ∃ g : B.Move j k,
      Later k (fun _ a => p _ (a.comp (g.comp f)))) : Later i p := by
  intro j f
  obtain ⟨k,g,r⟩ := h j f
  obtain ⟨l,g',s⟩ := r (.id _)
  exact ⟨l,g'.comp g,s⟩

lemma list {α : Type*} (l : List α) {p : ∀ j, B.Move i j → α → Prop}
    (h : ∀ x ∈ l, Later i (fun j f => p j f x)) :
    Later i (fun j f => ∀ x ∈ l, p j f x) := by
  induction l with
  | nil => exact always (by simp)
  | cons x xs ih =>
      simp only [List.forall_mem_cons] at h ⊢
      exact h.1.and (ih h.2)

lemma fin {α : Type*} [Finite α] {p : ∀ j, B.Move i j → α → Prop}
    (h : ∀ x, Later i (fun j f => p j f x)) :
    Later i (fun j f => ∀ x, p j f x) := by
  cases nonempty_fintype α
  simpa using list Finset.univ.toList (fun x _ => h x)

end Later
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
