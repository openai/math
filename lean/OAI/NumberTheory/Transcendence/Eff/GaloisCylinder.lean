module

public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.Eff.Determinism

/-!
# Finite-observation tasks for functions on a Galois group

`cylinder f A` asks for a list of algebraic numbers, such that if we get
`f x` on that list we can solve task `A x`. Use with `f` the identity on GQ,
or the inclusion from GK.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
universe u v

def cylinder {T : Type u} (f : T → GQ) (A : T → ETask) : ETask :=
  SOME l : List qbar, getE l ∧ₑ
    ALL x, getE (l.map (f x)) ⟶ₑ A x

namespace cylinder

lemma observe :
    Can (ALL (T : Type u) (f : T → GQ), INPUT a : qbar,
      cylinder f fun x => getE (f x a)) := by
  eff_intro T f a
  eff_use [a]
  eff_split
  · eff
  eff_intro x hx
  simp only [List.map_cons, List.map_nil] at hx
  eff_via [f x a][0]
  · eff
  · rfl

lemma eval :
    Can (ALL (T : Type u) (f : T → GQ) (A : T → ETask), cylinder f A ⟶ₑ
      ALL x, getE (f x : qbar → qbar) ⟶ₑ A x) := by
  eff_intro T f A h x _
  eff_obtain l (alg) := h
  eff_apply alg eff_snd x
  eff

lemma map :
    Can (ALL (T : Type u) (f : T → GQ) (A B : T → ETask),
      cylinder f A ⟶ₑ (ALL x, A x ⟶ₑ B x) ⟶ₑ cylinder f B) := by
  eff_intro T f A B h k
  eff_obtain l (alg) := h
  eff_use l
  eff_split
  · eff
  eff_intro x _
  eff_apply k x
  eff

lemma noData :
    Can (ALL (T : Type u) (f : T → GQ) (A : T → ETask),
      (ALL x, A x) ⟶ₑ cylinder f A) := by
  eff_intro T f A _
  eff_use []
  eff

lemma map₂ :
    Can (ALL (T : Type u) (f : T → GQ) (A B C : T → ETask),
      cylinder f A ⟶ₑ cylinder f B ⟶ₑ (ALL x, A x ⟶ₑ B x ⟶ₑ C x) ⟶ₑ cylinder f C) := by
  eff_intro T f A B C h i k
  eff_obtain l (a) := h
  eff_obtain m (b) := i
  eff_use l ++ m
  eff_split
  · eff
  eff_intro x _
  eff_apply k x
  · eff_apply a eff_snd x
    eff_via ((l ++ m).map (f x)).take l.length
    · eff
    · simp
  · eff_apply b eff_snd x
    eff_via ((l ++ m).map (f x)).drop l.length
    · eff
    · simp

lemma comp :
    Can (ALL (T : Type u) (f : T → GQ) (A : T → ETask) (U : Type v) (g : U → T),
      cylinder f A ⟶ₑ cylinder (fun y => f (g y)) (fun y => A (g y))) := by
  eff_intro T f A U g h
  eff_obtain l (a) := h
  eff_use l
  eff

private lemma list :
    Can (ALL (T : Type u) (f : T → GQ) (ι : Type v) [ERep ι] (A : T → ι → ETask),
      decEqE ι ⟶ₑ (INPUT i, cylinder f fun x => A x i) ⟶ₑ INPUT l : List ι,
        cylinder f fun x => INPUT i, ALL _ : i ∈ l, A x i) := by
  eff_intro T f ι _ A _ h
  eff_list_induction i is ih
  · eff_apply noData
    eff_intro x j hj
    eff_abort
    simp at hj
  · eff_apply map₂ T f (fun x => A x i)
      (fun x => INPUT j, ALL _ : j ∈ is, A x j)
    · eff_apply h i; eff
    · eff_apply ih
    eff_intro x _ k j hj
    eff_cases e : j = i
    · eff
    · rw [e]; eff
    eff_apply k j (by simpa [e] using hj)
    eff

lemma finite :
    Can (ALL (T : Type u) (f : T → GQ) (ι : Type v) [ERep ι] (A : T → ι → ETask),
      finData ι ⟶ₑ (INPUT i, cylinder f fun x => A x i) ⟶ₑ
        cylinder f fun x => INPUT i, A x i) := by
  eff_intro T f ι _ A fin h
  eff_obtain l hl := fin eff_snd
  eff_apply map T f (fun x => INPUT i, ALL _ : i ∈ l, A x i)
  · eff_apply list T f ι A l <;> eff
  eff_intro x k i
  eff_apply k i (hl i)
  eff

lemma imageGK [GQOrbit] :
    Can (ALL (K : IntermediateField ℚ ℂ) (α : Type u) [ERep α] (g : GK K → α),
      nfData K ⟶ₑ semiEqE α ⟶ₑ cylinder Subtype.val (fun x => getE (g x)) ⟶ₑ
        FIND l : List α, ∀ y, y ∈ l ↔ ∃ x, g x = y) := by
  eff_intro K α _ g _ heq h
  eff_obtain l (a) := h
  eff_obtain s hs := can_GK_orbit K l
  · eff
  · eff
  eff_obtain r hr : listAll s
  · eff
  choose σ hσ using fun t : s => (hs t).mp t.property
  eff_use r.map (fun t => g (σ t))
  · eff_have : getE (fun t => g (σ t))
    · eff_intro t
      eff_apply a eff_snd (σ t)
      rw [hσ]
      eff
    eff
  · intro y
    rw [List.mem_map]
    refine ⟨fun ⟨t,_,ht⟩ => ⟨σ t,ht⟩, ?_⟩
    rintro ⟨x,rfl⟩
    let t : s := ⟨l.map x.val, (hs _).mpr ⟨x, rfl⟩⟩
    refine ⟨t,hr t,?_⟩
    have : Eff t.val := Can.of_enumerate (by eff) _
    obtain ⟨v,hv⟩ := this
    obtain ⟨z,rfl⟩ := exists_EArg_out v
    exact deterministic heq.can (a.unwrap.2 (σ t) z (by rw [hσ]; exact hv))
      (a.unwrap.2 x z hv)

end cylinder
end OAI.NumberTheory.Transcendence.Effective
