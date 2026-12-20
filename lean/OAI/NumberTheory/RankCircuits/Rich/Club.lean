module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v

/-- Family predicate on a type over large domains. -/
structure Club (α : Type u) where
  member {I : Obj.{3}} (x : I → α) : Prop
  empty {I : Obj.{3}} (x : I → α) : (¬ Nonempty I) → member x
  pull {I J : Obj.{3}} {x : I → α} (f : J → I) :
    member x → IsInternal f → member (fun j => x (f j))
  split {I : Obj.{3}} {x : I → α} (p : IPred I) :
    member (fun i : ISub p => x (ival i)) →
    member (fun i : ISub (otherSide p) => x (ival i)) →
    member x

namespace Club
variable {I J : Obj.{3}} {α : Type u} {β : Type v}

def map (t : Club β) (f : α → β) : Club α where
  member x := t.member (fun i => f (x i))
  empty _ := t.empty _
  pull p h := t.pull p h
  split {_ x} p := t.split (x:=fun i => f (x i)) p

def space (s : Club α) : Space where
  Carrier := α
  plot x := s.member x
  empty h x := s.empty x h
  reindex h r := s.pull r h (isInternal_arr _)
  patch := by
    intro I p x y z hx hy l r
    apply s.split p
    · rw [show (fun i : ISub p => z (ival i)) = fun i => x (ival i)
          from funext fun i => l _ (by standardize; exact i.property)]
      exact s.pull _ hx (by is_internal)

    · rw [show (fun i : ISub (otherSide p) => z (ival i)) = fun i => y (ival i)
          from funext fun i => r _ (by standardize; exact i.property)]
      exact s.pull _ hy (by is_internal)

theorem viaKernel (s : Club α) {x : I → α}
    (h : OnKernel (fun i j => x i = x j))
    (l : ∀ (P : Probe) (r : P ⟶ᵢ I), s.member (fun p => x (r p))) : s.member x := by
  obtain ⟨_,r,q,e⟩ := h.factor
  exact (funext e) ▸ s.pull (fun i => q i) (l _ r) (by is_internal)

variable {X : α → Type v}

private def imp (s t : Club (Σ a, X a)) (x : I → α) :=
  ∀ y : (i : I) → X (x i), s.member (fun i => ⟨_,y i⟩) → t.member (fun i => ⟨_,y i⟩)

/-- Family preserves a condition from one club to another. -/
def Preserves (s t : Club (Σ a, X a)) (x : I → α) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u →
    ∀ y : (j : J) → X (x (u j)),
      s.member (fun j => ⟨_,y j⟩) → t.member (fun j => ⟨_,y j⟩)

def guard (s t : Club (Σ a, X a)) : Club α where
  member x := Preserves s t x
  empty _ e _ u _ _ _ := t.empty _ (fun ⟨j⟩ => e ⟨u j⟩)
  pull _ h f _ _ g := h _ _ (IsInternal.comp f g)
  split := by
    intro I x p l r J u w
    obtain ⟨u,rfl⟩ := w
    intro y hy
    apply t.split (icomp p u)

    · obtain ⟨v,e⟩ : ∃ v : ISub (icomp p u) ⟶ᵢ ISub p, ∀ j, ival (v j) = u (ival j) := by
        standardize; exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
      have a := l _ v (by is_internal)
      have b := (congrArg (fun f : _ → I => imp s t (fun j => x (f j))) (funext e)).mp a
      exact b _ (s.pull (fun j => ival j) hy (by is_internal))
    · obtain ⟨v,e⟩ : ∃ v : ISub (otherSide (icomp p u)) ⟶ᵢ ISub (otherSide p),
          ∀ j, ival (v j) = u (ival j) := by
        standardize; exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
      have a := r _ v (by is_internal)
      have b := (congrArg (fun f : _ → I => imp s t (fun j => x (f j))) (funext e)).mp a
      exact b _ (s.pull (fun j => ival j) hy (by is_internal))

end Club

def penaltyClub (G : Scale) : Club G.R where
  member := Penalty
  empty _ e := (Reward.const 0).congr (fun i => (e ⟨i⟩).elim)
  pull u h e := Reward.pull h u e
  split {_ x} p := Reward.split (x:=fun i => - x i) p

end OAI.NumberTheory.RankCircuits.NSA
