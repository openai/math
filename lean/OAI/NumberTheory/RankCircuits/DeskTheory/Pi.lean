module

public import OAI.NumberTheory.RankCircuits.DeskTheory.ReelProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}


abbrev proj {I : Type} {α : I → Type} (i : I) (x : ∀ i, α i) := x i

namespace Reel

/-- Family product. -/
def pi (x : ∀ i, Reel C (Ω i) (α i)) : Reel C (∀ i, Ω i) (∀ i, α i) where
  shot s := ∑ i, Shot.pull (proj i) ((x i).shot s)
  port u i := (x i).port (u i)

lemma pi_shot (s) : (pi x).shot s = ∑ i, Shot.pull (proj i) ((x i).shot s) := rfl

@[simp] lemma pi_port (u i) : (pi x).port u i = (x i).port (u i) := rfl

lemma pi_empty [IsEmpty I] (e : (∀ i, α i) ≃ Unit) (E : (∀ i, Ω i) ≃ Unit) :
    (pi x).Iso (unit C) e E :=
  ⟨by simp [pi_shot], funext (fun _ => rfl)⟩

lemma pi_split [DecidableEq I] (i : I) :
    (pi x).Iso ((x i).prod (pi (fun j : {j // j ≠ i} => x j)))
      (Equiv.piSplitAt i α) (Equiv.piSplitAt i Ω) where
  shot s := by
    rw [pi_shot, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [prod_shot, Shot.prod, pi_shot, map_add, map_sum, Shot.pull_pull]
    rfl
  port := rfl

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma pi_fold {M : Type*} [AddCommMonoid M]
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → M → Prop)
    (base : P (unit C) 0)
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {a b}, P u a → P v b → P (u.prod v) (a+b))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E a}, u.Iso v e E → P v a → P u a)
    (a : I → M) (hx : ∀ i, P (x i) (a i)) :
    P (pi x) (∑ i, a i) := by
  classical
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases isEmpty_or_nonempty I with hem|hne
    · let e (A : I → Type) : (∀ i, A i) ≃ Unit :=
        ⟨fun _ => (), fun _ i => isEmptyElim i, fun _ => funext (fun i => isEmptyElim i), fun _ => rfl⟩
      rw [Fintype.sum_empty]
      exact congr (pi_empty (e _) (e _)) base
    obtain ⟨i⟩ := hne
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact congr (pi_split i)
      (step (hx i) (ih _ (h ▸ Fintype.card_subtype_lt (not_not.mpr (rfl : i = i))) _ (fun j => hx j) rfl))

lemma pi_of
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → Prop)
    (base : P (unit C))
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B}, P u → P v → P (u.prod v))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E}, u.Iso v e E → P v → P u)
    (hx : ∀ i, P (x i)) : P (pi x) :=
  pi_fold (fun u (_ : ℕ) => P u) base (fun h k => step h k)
    (fun i h => congr i h) (fun _ => 0) hx

lemma Pulse.pi (hx : ∀ i, (x i).Pulse) : (pi x).Pulse :=
  pi_of Pulse stock_unit.toPulse Pulse.prod Iso.pulse hx

lemma Roll.pi (hx : ∀ i, (x i).Roll) : (pi x).Roll :=
  pi_of Roll stock_unit.roll Roll.prod Iso.roll hx

lemma Ported.pi (hx : ∀ i, (x i).Ported) : (pi x).Ported :=
  pi_of (fun x => x.Ported) stock_unit.ported (fun h k => h.prod k)
    (fun i h => i.ported h) hx

lemma unit_bill (v : Flavor K) : (0 : Shot C Unit).bill v = 0 := by
  have a := Shot.prod_bill (x := (0 : Shot C Unit)) (y := (0 : Shot C Unit)) v valid_zero valid_zero
  have b := Shot.pull_bill (x := (0 : Shot C Unit)) v valid_zero (Equiv.prodPUnit Unit)
  simp only [Shot.prod,map_zero,add_zero] at a b
  rw [b] at a
  exact add_left_cancel (a.symm.trans (add_zero _).symm)

lemma unit_price (v : Flavor K) : (unit C).price v 0 = 0 := by
  refine tendsto_nhds_unique (stock_unit.roll.tendsto_base v) ?_
  simp [unit_bill]

lemma pi_bill (s) (v : Flavor K) (hx : ∀ i, ((x i).shot s).cfg.Valid) :
    ((pi x).shot s).bill v = ∑ i, ((x i).shot s).bill v := by
  refine (pi_fold (x := x)
    (fun u a => (u.shot s).cfg.Valid ∧ (u.shot s).bill v = a)
    ⟨valid_zero, unit_bill v⟩ ?_ ?_ _ (fun i => ⟨hx i, rfl⟩)).2
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h k
    exact ⟨h.1.prod k.1, (Shot.prod_bill v h.1 k.1).trans (congrArg₂ _ h.2 k.2)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ E _ i h
    rw [i.shot]
    exact ⟨h.1.pull E.injective, (Shot.pull_bill v h.1 E).trans h.2⟩

end Reel

namespace Shot

variable {X : Type} {w : I → Shot C X} {s : Finset I}

omit [Fintype I] in
lemma cfg_sum : (∑ i ∈ s, w i).cfg = ∑ i ∈ s, (w i).cfg :=
  map_sum (⟨⟨cfg, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ Config S K X) _ _

omit [Fintype I] in
lemma q_sum : (∑ i ∈ s, w i).q = ∑ i ∈ s, (w i).q :=
  map_sum (⟨⟨q, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ ℝ) _ _

omit [Fintype I] in
lemma Adv.sum {x y z : I → Shot C X} (h : ∀ i ∈ s, Adv (x i) (y i) (z i)) :
    Adv (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Adv.zero (C := C) (Ω := X))
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Shot

namespace Reel

lemma pi_cfg (s) : ((pi x).shot s).cfg = ∑ i, pull (proj i) ((x i).shot s).cfg :=
  Shot.cfg_sum

lemma pi_q (s) : ((pi x).shot s).q = ∑ i, ((x i).shot s).q :=
  Shot.q_sum

lemma pi_trial (T : ∀ i, Config S K (α i)) (s) :
    (pi x).trial (∑ i, pull (proj i) (T i)) s =
      ∑ i, Shot.pull (proj i) ((x i).trial (T i) s) := by
  ext1
  · simp only [trial_cfg, pi_cfg, map_sum, Shot.cfg_sum, Shot.cfg_pull, map_add, pull_pull,
      Finset.sum_add_distrib]
    rfl
  · rw [trial_q, pi_q, Shot.q_sum]
    rfl

lemma pi_port_congr (h : ∀ i, (x i).port = (y i).port) : (pi x).port = (pi y).port :=
  funext fun _ => funext fun i => congrFun (h i) _

lemma Joined.pi (h : ∀ i, Joined (x i) (y i) (z i)) : Joined (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  adv hs ht := Shot.Adv.sum (fun i _ => ((h i).adv hs ht).pull _)

lemma Scaled.pi {r} (h : ∀ i, Scaled (x i) (y i) r) : Scaled (pi x) (pi y) r where
  port := pi_port_congr (fun i => (h i).port)
  eq hs := by
    rw [pi_shot, pi_shot, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq hs, Shot.pull_scale]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Reaches.pi (h : ∀ i, (x i).Reaches (y i)) : (pi x).Reaches (pi y) := by
  choose d pulse port join using h
  exact ⟨_, Pulse.pi pulse, Ported.pi port, Joined.pi join⟩

lemma price_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) {T : ∀ i, Config S K (α i)}
    (hT : ∀ i, (T i).Good) :
    (pi x).price v (∑ i, pull (proj i) (T i)) = ∑ i, (x i).price v (T i) := by
  refine tendsto_nhds_unique ((Roll.pi hx).tendsto v (by simp [hT])) ?_
  refine (tendsto_finsetSum _ (fun i _ => (hx i).tendsto v (hT i))).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [pi_trial]
  exact (pi_bill (x := fun i => ⟨(x i).trial (T i), (x i).port⟩) s v
    (fun i => (hx i).trial_valid (hT i) hs)).symm

lemma base_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) :
    (pi x).price v 0 = ∑ i, (x i).price v 0 := by
  simpa using price_pi hx v (fun _ => good_zero)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
