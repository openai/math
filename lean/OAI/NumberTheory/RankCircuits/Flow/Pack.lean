module

public import OAI.NumberTheory.RankCircuits.Flow.Rank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow} {A B : Type}

namespace Ctx

@[simp] theorem height_nil : (Ctx.nil F).height = 0 := by
  unfold height; exact Finset.sum_of_isEmpty _

@[simp] theorem height_single (d : F.Desk) : (Ctx.single d).height = F.ht d := by
  unfold height; rw [Fintype.sum_unique]

@[simp] theorem height_prod (c c' : F.Ctx) :
    (c.prod c').height = c.height + c'.height := by
  rw [height, Fintype.sum_sum_type]; rfl

end Ctx

namespace Deck

/-- An available height budget (not the final regularized height). -/
def Budget (x : Deck F A) (h : ℝ) : Prop :=
  ∃ (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A), mk c s f = x ∧ c.height ≤ h

theorem budget_mk (c : F.Ctx) (s) (f : c.Ω → A) :
    (mk c s f).Budget c.height :=
  ⟨c, s, f, rfl, le_rfl⟩

theorem exists_budget (x : Deck F A) : ∃ h, x.Budget h := by
  induction x using induction; exact ⟨_, budget_mk ..⟩

theorem budget_point (a : A) : (point a : Deck F A).Budget 0 := by
  rw [point, ← Ctx.height_nil (F := F)]
  exact budget_mk ..

section
variable {x : Deck F A} {y : Deck F B} {h k : ℝ}

theorem Budget.nonneg [Laws F] (p : x.Budget h) : 0 ≤ h := by
  obtain ⟨_, _, _, _, l⟩ := p
  exact le_trans (Finset.sum_nonneg (fun _ _ ↦ Laws.ht_nonneg _)) l

theorem Budget.mono (p : x.Budget h) (l : h ≤ k) : x.Budget k := by
  obtain ⟨c, s, f, e, b⟩ := p
  exact ⟨c, s, f, e, b.trans l⟩

theorem Budget.push (p : x.Budget h) (g : A → B) : (x.push g).Budget h := by
  obtain ⟨c, s, f, rfl, l⟩ := p
  exact ⟨c, s, g ∘ f, rfl, l⟩

theorem Budget.prod (p : x.Budget h) (q : y.Budget k) :
    (x.prod y).Budget (h + k) := by
  obtain ⟨c, s, f, rfl, l⟩ := p
  obtain ⟨c', s', g, rfl, m⟩ := q
  rw [prod_mk]
  exact (budget_mk ..).mono (by rw [Ctx.height_prod]; exact add_le_add l m)

variable [AddCommGroup A] [AddCommGroup B]

theorem Budget.map (p : x.Budget h) (f : A →+ B) : (x.map f).Budget h :=
  p.push f

theorem budget_zero : (0 : Deck F A).Budget 0 := budget_point 0

theorem Budget.add {z : Deck F A} (p : x.Budget h) (q : z.Budget k) :
    (x + z).Budget (h + k) :=
  (p.prod q).push (fun a ↦ a.1 + a.2)

theorem budget_sum {ι : Type*} {s : Finset ι} {x : ι → Deck F A} {h : ι → ℝ}
    (p : ∀ i ∈ s, (x i).Budget (h i)) :
    (∑ i ∈ s, x i).Budget (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (budget_zero (F := F) (A := A))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self ..)).add
      (ih fun j hj ↦ p j (Finset.mem_insert_of_mem hj))

end

/-! Entropy preorder -/

variable [AddCommGroup A] [AddCommGroup B]

/-- A preorder testing entropy after mapping and adding any noise. -/
instance : LE (Deck F A) :=
  ⟨fun x y ↦ ∀ ⦃B : Type⦄ [AddCommGroup B] (f : A →+ B) (z : Deck F B),
     (x.map f + z).ent ≤ (y.map f + z).ent⟩

instance : Preorder (Deck F A) where
  le_refl _ := fun ⦃_⦄ [_] _ _ ↦ le_rfl
  le_trans _ _ _ h k := fun ⦃_⦄ [_] f z ↦ (h f z).trans (k f z)

theorem ent_mono {x y : Deck F A} (h : x ≤ y) : x.ent ≤ y.ent := by
  simpa using h (.id A) 0

theorem map_mono (f : A →+ B) {x y : Deck F A} (h : x ≤ y) :
    x.map f ≤ y.map f := by
  intro _ _ g z
  rw [map_map, map_map]
  exact h _ z

instance : AddLeftMono (Deck F A) := by
  constructor
  intro w x y h
  change w + x ≤ w + y
  rw [add_comm w, add_comm w]
  intro _ _ f z
  rw [add_map, add_map, add_assoc, add_assoc]
  exact h _ _

theorem prod_mono {x x' : Deck F A} {y y' : Deck F B} (h : x ≤ x') (k : y ≤ y') :
    x.prod y ≤ x'.prod y' := by
  rw [prod_eq, prod_eq]
  exact add_le_add (map_mono _ h) (map_mono _ k)

@[simp] theorem nonneg [Laws F] (x : Deck F A) : 0 ≤ x := by
  intro _ _ f z
  rw [zero_map, zero_add]
  exact ent_le_add' ..

theorem mk_le [Laws F] {c c' : F.Ctx} {f : c.Ω → A} {f' : c'.Ω → A}
    (h : c.Dom f c' f') (s s') :
    mk c s f ≤ mk c' s' f' := by
  intro _ _ g z
  obtain ⟨d, r, k, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, add_mk, ent_mk, ent_mk]
  exact h.2 d (fun a b ↦ g a + k b)

end Deck

namespace Packet

variable (p : Packet F A)

/-- Deck from a packet, with start zero. -/
def deck : Deck F A := .mk (.single p.desk) 0 p.signal

theorem deck_fullAt : p.deck.FullAt 0 := ⟨_, _, p.inj, rfl⟩
theorem deck_full : p.deck.Full := p.deck_fullAt.full

theorem budget : p.deck.Budget (F.ht p.desk) := by
  rw [← Ctx.height_single]
  exact Deck.budget_mk ..

@[simp] theorem ent_deck [Laws F] : p.deck.ent = F.e p.desk := by
  rw [deck, Deck.ent_mk, p.ent]

@[simp] theorem support_deck : p.deck.support = Set.range p.signal := rfl

def map (f : A → B) (inj : Function.Injective f) : Packet F B :=
  ⟨p.desk, f ∘ p.signal, inj.comp p.inj⟩

@[simp] theorem deck_map (f : A → B) (inj : Function.Injective f) :
    (p.map f inj).deck = p.deck.push f := rfl

end Packet

namespace Deck

theorem fresh [Good F] {s : Set A} (hs : s.Finite) (ne : s.Nonempty) :
    ∃ p : Packet F A, p.deck.support = s ∧ F.ht p.desk = 0 ∧
      p.deck.ent = Real.log (Nat.card s) := by
  let := hs.fintype
  have : Nonempty s := ne.coe_sort
  obtain ⟨q, surj, ht, e⟩ := Good.fresh (F := F) s
  let p := q.map Subtype.val Subtype.val_injective
  refine ⟨p, ?_, ht, p.ent_deck.trans e⟩
  exact (surj.range_comp Subtype.val).trans Subtype.range_coe

variable [AddCommGroup A] [AddCommGroup B] [Good F]

theorem Budget.pack {x : Deck F A} {h : ℝ} (b : x.Budget h) :
    ∃ p : Packet F A, p.deck ≤ x ∧ p.deck.ent = x.ent ∧
      p.deck.support ⊆ x.support ∧ F.ht p.desk ≤ h := by
  obtain ⟨c, s, f, rfl, l⟩ := b
  obtain ⟨p, hp, e, m⟩ := Good.pack c f
  rw [ent_mk]
  exact ⟨p, mk_le hp _ _, p.ent_deck.trans e, hp.1, m.trans l⟩

theorem pack (x : Deck F A) :
    ∃ p : Packet F A, p.deck ≤ x ∧ p.deck.ent = x.ent ∧
      p.deck.support ⊆ x.support := by
  obtain ⟨_, b⟩ := x.exists_budget
  obtain ⟨p, h, e, s, -⟩ := b.pack
  exact ⟨p, h, e, s⟩

/-- An arbitrary-target version of `Full.ent_dpi`, paying one extra defect. -/
theorem ent_dpi (y x : Deck F A) (b : Deck F B) (f : A →+ B) :
    (b + y.map f + x.map f).ent ≤
      (b + y.map f).ent + ((y + x).ent - y.ent) + y.defect := by
  obtain ⟨p, h, e, -⟩ := y.pack
  let q := p.deck
  calc
    _ ≤ (b + q.map f + y.map f + x.map f).ent :=
      ent_mono (add_le_add_left (add_le_add_left (le_add_of_nonneg_right (nonneg _)) _) _)
    _ ≤ (b + q.map f + y.map f).ent + ((q + x).ent - q.ent) := by
      rw [add_right_comm b]
      exact p.deck_full.ent_dpi x _ f
    _ ≤ (b + q.map f).ent + ((q + y).ent - q.ent) + ((q + x).ent - q.ent) :=
      add_le_add_left (p.deck_full.ent_dpi y b f) _
    _ ≤ _ := by
      rw [add_right_comm (b + q.map f).ent, show q.ent = y.ent from e]
      exact add_le_add (add_le_add
          (ent_mono (add_le_add_right (map_mono _ h) _))
          (sub_le_sub_right (ent_mono (add_le_add_left h _)) _))
        (sub_le_sub_right (ent_mono (add_le_add_left h _)) _)

theorem defect_map (x : Deck F A) (f : A →+ B) :
    (x.map f).defect ≤ 2 * x.defect := by
  have h := x.ent_dpi x 0 f
  rw [zero_add] at h
  unfold defect at *
  linarith

theorem ent_fusion (x : Deck F A) (b : Deck F B) (f g : A →+ B) :
    (b + (x.map f + x.map g) + x.map (f - g)).ent ≤
      (b + (x.map f + x.map g)).ent + 5 * x.defect := by
  have h := (x.prod x).ent_dpi (x.map (antidiag A)) b (f.coprod g)
  rw [prod_coprod, map_map, coprod_antidiag, defect_prod] at h
  exact h.trans (by linarith [x.fusion_excess])

end Deck
end OAI.NumberTheory.RankCircuits.Flow
