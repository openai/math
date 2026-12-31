module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rendezvous

/-!
# Pairing capsule wheels along a lens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}
variable {L : Lens e U e'} (C : L.Grade R R') {β : Type}

namespace Panel
variable {J : Type} (p : Panel R J β)
variable (v : ∀ i j, β → (R' i).Mover (p.word j))

@[instance_reducible]
def peer (i) : Panel (R' i) J β := ⟨p.word,v i⟩

lemma drive_match (h : ∀ j d, C.MoverRel (p.spark j d) (fun i => v i j d)) (xs) :
    ∃ ped, ∀ d w A, C.Turn ped (p.drive d w xs A) (fun i => (p.peer v i).drive d w xs A) := by
  induction xs with
  | nil =>
    refine ⟨L.unit,fun d w A => ?_⟩
    by_cases a : A = ∅
    · subst A
      simp only [drive]
      exact C.stillTurn _
    · simp only [drive, dite_eq_right a]
      exact L.pas_zero ..
  | cons a xs ih =>
    obtain ⟨c,m⟩ := ih
    obtain ⟨t,b⟩ := h a.1 a.2
    refine ⟨L.tensor c t,fun d w A => ?_⟩
    simp only [drive]
    exact (m d w _).wrap (b.arrow _) _

lemma grab_match [Finite J] [Finite β]
    (h : ∀ j d, C.MoverRel (p.spark j d) (fun i => v i j d)) :
    ∃ c, ∀ d w, C.CarRel c c (p.grab d w) (fun i => (p.peer v i).grab d w) := by
  obtain ⟨c,t⟩ := p.drive_match C v h (all J β)
  unfold Lens.Grade.Turn at t
  exact ⟨c, fun d w => ((t d w _).seq (L.braid _ c)).rel⟩

end Panel

namespace Capsule
variable [Finite β]

theorem matched {n : ℕ} (c : Capsule R n β) (v : ∀ i j, β → (R' i).Mover (c.word j))
    (h : ∀ j d, C.MoverRel (c.spark j d) (fun i => v i j d))
    {A'} (cross : L.Cross c.aux A') (d) :
    Grid.Matched C (c.frame d) (fun i => (c.issue (v i) (A' i)).frame d) := by
  obtain ⟨p,t⟩ := c.panel.grab_match C v h
  exact ⟨⟨c.k, ⟨_, _, p, c.word, _, _, t d⟩, c.anchor,_,_,cross⟩, rfl,
    .of_forall fun _ => rfl⟩

end Capsule

omit [Serre.Available.{0}] in
theorem pairMintLaw : PairMintLaw where
  pair := by
    intro _ I U B H B' H' e e' R R' L C β _ P pass post K F K' F' c sub slots kits fresh chip h
    obtain ⟨A,X,⟨a⟩,p,q⟩ :=
      fresh (side P.n c.k ^ P.n) (by unfold side; positivity)
    rw [Nat.cast_pow] at p
    simp only [Nat.cast_pow] at q

    choose w m g using fun j d => chip _ d _ { h.chip j with inside := fun _ => id }
      _ (h.spark j d)
    let l := c.issue c.spark A
    let v (i j d) := w j d i
    refine ⟨l,fun i => l.issue (v i) (X i),
      ⟨rfl,rfl,⟨h.chip,h.disj,h.spark,h.anchor,h.anchor_disj,h.balance,p⟩⟩,
      ?_,l.matched C v m a⟩
    filter_upwards [q,kits,eventually_all.mpr (fun j => eventually_all.mpr (g j))]
      with i px k sp
    exact ⟨rfl,rfl,⟨fun j => (h.chip j).enlarge k sub slots,h.disj,sp,
      h.anchor,h.anchor_disj,h.balance,px⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
