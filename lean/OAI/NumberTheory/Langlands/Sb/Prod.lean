module

public import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Direct sum of subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.Sb
open scoped Ac
open bip

variable {C : Ac} [Abel C] {X Y Z W : C}

theorem prod_mono {S S' : Sb X} {T T' : Sb Y} (h : S ≤ S') (g : T ≤ T') :
    S.prod T ≤ S'.prod T' :=
  fun _ a => ⟨h a.1, g a.2⟩

theorem prod_le {S : Sb X} {T : Sb Y} {P : Sb (bip X Y)} :
    S.prod T ≤ P ↔ S ≤ inl.pull P ∧ T ≤ inr.pull P := by
  constructor
  · intro h
    constructor
    · intro x hx
      rw [Mor.mem_pull]
      have hp : pair x 0 ∈ S.prod T := by simp [hx]
      simpa [pair] using h hp
    · intro y hy
      rw [Mor.mem_pull]
      have hp : pair 0 y ∈ S.prod T := by simp [hy]
      simpa [pair] using h hp
  · rintro ⟨h, k⟩ p hp
    have hm : pair (fst.act p) (snd.act p) ∈ P := P.add_mem (h hp.1) (k hp.2)
    simpa using hm

theorem prod_sup (S S' : Sb X) (T T' : Sb Y) :
    (S ⊔ S').prod (T ⊔ T') = S.prod T ⊔ S'.prod T' := by
  apply eq_of_forall_ge_iff
  intro P
  simp only [prod_le, sup_le_iff]
  exact and_and_and_comm

theorem prod_inf (S S' : Sb X) (T T' : Sb Y) :
    (S ⊓ S').prod (T ⊓ T') = S.prod T ⊓ S'.prod T' :=
  ext fun _ => and_and_and_comm

@[simp] theorem prod_top_top : (⊤ : Sb X).prod (⊤ : Sb Y) = ⊤ :=
  top_unique fun _ _ => ⟨trivial, trivial⟩

@[simp] theorem prod_bot_bot : (⊥ : Sb X).prod (⊥ : Sb Y) = ⊥ :=
  bot_unique fun _ h => el_ext (by simpa using h.1) (by simpa using h.2)

variable (S : Sb X) (T : Sb Y) (U : Sb Z)

@[simp] theorem push_fst_prod : fst.push (S.prod T) = S := by
  apply ext; intro x
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h.1
  · exact fun hx => ⟨pair x 0, by simp [hx], by simp⟩

@[simp] theorem push_snd_prod : snd.push (S.prod T) = T := by
  apply ext; intro y
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h.2
  · exact fun hy => ⟨pair 0 y, by simp [hy], by simp⟩

theorem push_map_prod (f : Mor X Z) (g : Mor Y W) :
    (bip.map f g).push (S.prod T) = (f.push S).prod (g.push T) := by
  apply ext; intro p
  simp only [Mor.mem_push, mem_prod]
  constructor
  · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨⟨_, hq, by simp⟩, ⟨_, hq', by simp⟩⟩
  · rintro ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩
    exact ⟨pair x y, by simp [hx, hy], by simp [ex, ey]⟩

theorem pull_map_prod (f : Mor Z X) (g : Mor W Y) :
    (bip.map f g).pull (S.prod T) = (f.pull S).prod (g.pull T) := by
  apply ext; intro p
  simp

private theorem push_iso_eq (e : IsoA X Y) (h : ∀ x, x ∈ S ↔ e.hom x ∈ T) :
    e.hom.push S = T := by
  apply ext; intro y
  constructor
  · rintro ⟨_, hx, rfl⟩
    exact (h _).mp hx
  · exact fun hy => ⟨e.inv y, (h _).mpr (by simpa), by simp⟩

theorem push_swap_prod : (bip.swap X Y).hom.push (S.prod T) = T.prod S :=
  push_iso_eq _ _ _ fun _ => by
    simp only [bip.swap, lift_apply, mem_prod,
      fst_pair, snd_pair]
    exact and_comm

theorem push_assoc_prod :
    (bip.assoc X Y Z).hom.push ((S.prod T).prod U) = S.prod (T.prod U) :=
  push_iso_eq _ _ _ fun _ => by
    simp only [bip.assoc, lift_apply, mem_prod, Mor.seq_apply,
      fst_pair, snd_pair]
    exact and_assoc

/-- Being split with prescribed second factor is interval-closed. -/
theorem prod_interval {S S' : Sb X} {T : Sb Y} {P : Sb (bip X Y)}
    (h : S.prod T ≤ P) (h' : P ≤ S'.prod T) :
    (fst.push P).prod T = P := by
  apply le_antisymm _ (fun p hp => ⟨⟨p, hp, rfl⟩, (h' hp).2⟩)
  rintro p ⟨⟨q, hq, e⟩, hp⟩
  have hd : p - q ∈ P :=
    h ⟨by simp [e], by simpa using T.sub_mem hp (h' hq).2⟩
  simpa using P.add_mem hd hq

end OAI.NumberTheory.Langlands.Sb

