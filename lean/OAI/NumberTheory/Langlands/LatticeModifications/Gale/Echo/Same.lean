module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunt
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-! # Shunting between the same orders -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup.Scope.Quake

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {D : Type}
  {x : D → q.String s} {y : D → q'.String t}

def Echo (x : D → q.String s) (y : D → q'.String t) : Prop :=
  ∀ ⦃c : Canopy x⦄ ⦃P N⦄, c.Good P N →
    ∃ d : Canopy y, d.Good P N ∧ d.volt = c.volt ∧
      ∀ ⦃X P r m f ξ⦄, c.Accent X P r m f ξ → d.Accent X P r m f ξ

lemma Echo.refl (x : D → q.String s) : Echo x x := by
  intro c _ _ hc
  exact ⟨c,hc,rfl,fun _ _ _ _ _ _ h => h⟩

lemma Echo.same (h : q.Same s q' t) (e : ∀ d, Ident (x d) (y d)) : Echo x y := by
  have hsolo : ∀ x : D → (q.solo s).String false, ∀ y : D → (q'.solo t).String false,
      (∀ d, Ident (x d) (y d)) → Echo x y := by
    rw [h.solo_eq]
    intro x y he
    obtain rfl : x = y := funext fun d => (he d).eq
    exact Echo.refl _
  intro c P N hc
  obtain ⟨d,hd,hv,ha⟩ := hsolo x y (fun z => ⟨(e z).lat, (e z).aux⟩)
    (c := ⟨c.panel,c.spur,c.port⟩) ⟨hc.face,hc.spur,hc.walk,hc.bound⟩
  refine ⟨⟨d.panel,d.spur,d.port⟩, ⟨hd.face,hd.spur,hd.walk,hd.bound⟩, hv, ?_⟩
  intro _ _ _ _ _ _ k
  have w := ha ⟨k.face,k.spur,k.arrival⟩
  exact ⟨w.face,w.spur,w.arrival⟩

lemma Echo.ordinary (h : q.shape.Ordinary) (x : D → q.Pair) (s t : Bool) :
    Echo (fun d => (x d).string s) (fun d => (x d).string t) :=
  Echo.same (same_of h s t) fun d => ordinary_pair h (x d) s t

lemma Echo.relay (h : Echo x y) (u : ℝ) : Relay x y 1 u 0 := by
  intro P _ _ c hc
  obtain ⟨d,hd,v,a⟩ := h hc
  simp only [Nat.cast_one, one_mul, add_zero]
  refine ⟨d, hd.mono (le_max_left ..) (Nat.le_succ _), v, ?_⟩
  intro _ _ _ _ _ _ k
  exact (a k).mono (le_max_left ..) le_rfl le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
