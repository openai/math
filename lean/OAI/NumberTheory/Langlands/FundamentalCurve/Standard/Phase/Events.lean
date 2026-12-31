module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.DialLab

/-!
# Events used for phase tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

variable {k : Type} [Field k] (C : Canvas k)
open LieQuotient

def Clear (S : Cof) (q : LieQuotient C.K) :=
  C.D.circles.inertia S.val ≤ q.kernel

def Shown (S : Cof) (d : Set C.K) :=
  ∃ q, Clear C S q ∧ Through q d

variable {C} {S : Cof} {d e : Set C.K}

namespace Shown

lemma thin (h : Shown C S d) : Thin d :=
  let ⟨_,_,h⟩ := h; h.thin

lemma inter (h : Shown C S d) (g : Shown C S e) : Shown C S (d ∩ e) := by
  obtain ⟨q,k,h⟩ := h
  obtain ⟨r,l,g⟩ := g
  refine ⟨q ⊔ r,?_,(h.mono le_sup_left).inter (g.mono le_sup_right)⟩
  rw [Clear,kernel_sup]; exact le_inf k l

lemma pull {f : Set (C.GroupAt S)} (h : Thin f) : Shown C S (C.proj S ⁻¹' f) := by
  obtain ⟨q,h⟩ := h
  refine ⟨_,?_, h.preimage _ (C.D.circles.proj_surjective _)⟩
  rw [Clear,kernel_ofHom]
  intro x m
  have : C.proj S x = 1 := (C.D.circles.proj_eq_one _ _).mpr m
  change q.proj (C.proj S x) = 1
  rw [this,map_one]

lemma univ : Shown C S Set.univ := pull .univ
lemma empty : Shown C S ∅ := pull .empty

end Shown
def notes [Meshes] (C : Canvas k) : C.Events where
  reg := Shown C
  mono := by
    rintro _ _ _ ⟨q,k,h⟩ s
    exact ⟨q,(C.D.circles.inertia_mono _ s).trans k,h⟩
  compl := by
    rintro _ _ ⟨_,k,h⟩
    exact ⟨_,k,h.compl⟩
  slide := by
    rintro _ _ x ⟨_,k,h⟩
    exact ⟨_,k,h.slide x⟩
  basis o m := by
    obtain ⟨_,h,g,x,s⟩ := Thin.basis (o.mem_nhds m)
    exact ⟨_,.pull h,by rwa [g.interior_eq],s⟩

structure Emits (S : Cof) (u : C.Dial) : Prop where
  univ : u Set.univ = 1
  empty : u ∅ = 0
  compl {d : Set C.K} : Shown C S d → u dᶜ = 1 - u d
  inter {d e : Set C.K} : Shown C S d → Shown C S e → u d * u e = u (d ∩ e)

namespace Emits
variable {u : C.Dial} (h : Emits S u)
include h

lemma prod (l : List (Set C.K)) (s : ∀ d ∈ l, Shown C S d) :
    ∃ d, Shown C S d ∧ u d = (l.map u).prod ∧ ∀ e ∈ l, d ⊆ e := by
  induction l with
  | nil => exact ⟨_,.univ,h.univ,by simp⟩
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at *
    obtain ⟨d,t,eq,w⟩ := ih s.2
    exact ⟨_,s.1.inter t,by simp [← h.inter s.1 t,eq],Set.inter_subset_left,
      fun _ m => Set.inter_subset_right.trans (w _ m)⟩
lemma tests [Meshes] : (notes C).Tests S u where
  idem a := by rw [h.inter a a,Set.inter_self]
  compl := h.compl
  meets l s n := by
    obtain ⟨d,_,eq,w⟩ := h.prod l s
    have : d.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      rintro rfl; exact n (eq.symm.trans h.empty))
    obtain ⟨g,m⟩ := this
    exact ⟨g,fun _ a => w _ a m⟩

lemma commute (a : Shown C S d) (b : Shown C S e) : Commute (u d) (u e) := by
  show _ * _ = _
  rw [h.inter a b,h.inter b a,Set.inter_comm]

end Emits

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
