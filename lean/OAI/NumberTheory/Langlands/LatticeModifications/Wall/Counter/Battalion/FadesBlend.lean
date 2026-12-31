module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Fades

/-! # Compactness for faded identities -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion

variable {R : Roster} {S : Shape R} {σ : Type}
  {B : Battalion S σ} [B.Rich] [Finite σ] {i : B.I}
  {x y z : (B.q i).desk.Script} {q : ℂ}

lemma later_blend
    (h : ∀ ⦃d e f P Q U⦄, (d,P) ∈ x → (e,Q) ∈ y → (f,U) ∈ z →
      Fades i ((B.q i).extent d ∩ (B.q i).extent e ∩ (B.q i).extent f)
        (P - (Q + q • U))) :
    Later i (fun j a => (B.q j).desk.Blend (a.script x) (a.script y) q (a.script z)) := by
  have p : Later i (fun j a => ∀ s ∈ x, ∀ t ∈ y, ∀ u ∈ z,
      (B.q j).desk.ZeroOn [a.depth s.1,a.depth t.1,a.depth u.1]
        (a.poly (s.2 - (t.2 + q • u.2)))) :=
    .list _ fun _ hs => .list _ fun _ ht => .list _ fun _ hu =>
      (h hs ht hu).triple (by rfl)
  refine p.mono ?_
  intro j a l _ _ _ _ _ _ hs ht hu
  obtain ⟨_,_,ms,rfl,rfl⟩ := a.hom.mem_script.mp hs
  obtain ⟨_,_,mt,rfl,rfl⟩ := a.hom.mem_script.mp ht
  obtain ⟨_,_,mu,rfl,rfl⟩ := a.hom.mem_script.mp hu
  simpa using l _ ms _ mt _ mu


lemma later_agree
    (h : ∀ ⦃d e P Q⦄, (d,P) ∈ x → (e,Q) ∈ y →
      Fades i ((B.q i).extent d ∩ (B.q i).extent e) (P - Q)) :
    Later i (fun j a => (B.q j).desk.Agree (a.script x) (a.script y)) := by
  have p : Later i (fun j a => ∀ s ∈ x, ∀ t ∈ y,
      (B.q j).desk.ZeroOn [a.depth s.1,a.depth t.1] (a.poly (s.2 - t.2))) :=
    .list _ fun _ hs => .list _ fun _ ht => (h hs ht).pair (by rfl)
  refine p.mono ?_
  intro j a l _ _ _ _ hs ht
  obtain ⟨_,_,ms,rfl,rfl⟩ := a.hom.mem_script.mp hs
  obtain ⟨_,_,mt,rfl,rfl⟩ := a.hom.mem_script.mp ht
  simpa using l _ ms _ mt

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
