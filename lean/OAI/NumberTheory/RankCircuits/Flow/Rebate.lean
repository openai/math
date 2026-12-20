module

public import OAI.NumberTheory.RankCircuits.Flow.Pi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow}

namespace Request

def mass (r : Request F) : ℝ := ∑ v ∈ r.places, F.weight v * r.depth v

theorem mass_nonneg [Laws F] (r : Request F) : 0 ≤ r.mass :=
  Finset.sum_nonneg (fun v h ↦ mul_nonneg (Laws.weight_nonneg v) (r.ok v h))

def nil (F : Flow) : Request F := ⟨∅, 0, by simp⟩
@[simp] theorem mass_nil : (nil F).mass = 0 := by simp [nil, mass]

end Request

namespace Deck

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Flow rebate, aligning all starts at zero. -/
def charge (r : Request F) (x : Deck F A) (f : A →+ B) : ℝ :=
  ∑ v ∈ r.places, F.weight v *
    (r.depth v * (x.map f).ent -
      (x.retime (fun _ ↦ 0)).rank (some v) (.exact (r.depth v) f))

@[simp] theorem charge_nil (x : Deck F A) (f : A →+ B) :
    charge (.nil _) x f = 0 := by simp [charge, Request.nil]

/-- A kernel should account for at least all of the entropy drop. -/
structure Kernel (x : Deck F A) (f : A →+ B) (k : Deck F A) : Prop where
  le : k ≤ x
  zero : (k.map f).ent = 0
  size : x.ent ≤ k.ent + (x.map f).ent

def gap (m : ℕ) (x y : Deck F A) : ℝ :=
  2 * (x + m • y).ent - x.ent - y.ent

section

variable [Laws F] (x y z : Deck F A) (f : A →+ B) (m : ℕ)

theorem charge_mk (r : Request F) (c : F.Ctx) (s) (g : c.Ω → A) :
    charge r (mk c s g) f = r.rebate c (f ∘ g) := by
  simp only [charge, Request.rebate, map_mk, ent_mk, retime_mk, rank_mk, Test.exact_pull]
  rfl

theorem charge_nonneg (r : Request F) : 0 ≤ charge r x f := by
  obtain ⟨c, s, g, rfl⟩ := x.exists_mk
  rw [charge_mk]
  exact Finset.sum_nonneg (fun v h ↦ mul_nonneg (Laws.weight_nonneg v)
    (sub_nonneg.mpr (Laws.aligned _ _ _ (r.ok v h) _)))

@[simp] theorem charge_block (r : Request F) (I : Type) [Fintype I] :
    charge r (x.block I) (rows f I) = Fintype.card I * charge r x f := by
  rw [charge, charge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_rows, ent_block, retime_block, rank_block_exact]
  ring

theorem Kernel.block {x k : Deck F A} {f : A →+ B} (h : Kernel x f k)
    (I : Type) [Fintype I] :
    Kernel (x.block I) (rows f I) (k.block I) where
  le := block_mono I h.le
  zero := by rw [map_rows, ent_block, h.zero, mul_zero]
  size := by
    rw [ent_block, ent_block, map_rows, ent_block, ← mul_add]
    exact mul_le_mul_of_nonneg_left h.size (by positivity)

theorem zero_entropy_add {x y : Deck F A} (hx : x.ent = 0) (hy : y.ent = 0) :
    (x + y).ent = 0 :=
  le_antisymm ((ent_add_le ..).trans (by rw [hx, hy, add_zero])) (ent_nonneg _)

theorem zero_entropy_nsmul {x : Deck F A} (hx : x.ent = 0) :
    (m • x).ent = 0 :=
  le_antisymm ((ent_nsmul_le ..).trans (by rw [hx, mul_zero])) (ent_nonneg _)

/-- The key kernel estimate via mixed Ruzsa internally. -/
theorem ent_kernel {k : Deck F A} (zero : (k.map f).ent = 0) :
    k.ent + (x.map f).ent ≤ (k + x).ent := by
  simpa [zero] using ent_change k x f

theorem Kernel.estimate {x k : Deck F A} {f : A →+ B} (h : Kernel x f k) :
    k.ent + (x.map f).ent ≤ x.ent + x.defect := by
  rw [defect, add_sub_cancel]
  exact (ent_kernel _ _ h.zero).trans (ent_mono (add_le_add_left h.le _))

/-! Gap identities -/

@[simp] theorem gap_zero : gap m x 0 = x.ent := by
  simp [gap]; ring

theorem gap_mono {m n : ℕ} (l : m ≤ n) : gap m x y ≤ gap n x y := by
  have h : (x + m • y).ent ≤ (x + n • y).ent :=
    ent_mono (add_le_add_right (nsmul_le_nsmul_left y.nonneg l) x)
  unfold gap; linarith

theorem gap_nonneg {m : ℕ} (pos : 0 < m) : 0 ≤ gap m x y := by
  refine le_trans ?_ (gap_mono x y (show 1 ≤ m from pos))
  rw [gap, one_smul]
  linarith [x.ent_le_add y, x.ent_le_add' y]

omit [Laws F] in
theorem gap_le_of_dom {y z : Deck F A} (h : y ≤ z) (e : z.ent ≤ y.ent) :
    gap m x y ≤ gap m x z :=
  sub_le_sub (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (ent_mono (add_le_add_right (nsmul_le_nsmul_right h m) x))
    (by norm_num)) _) e

@[simp] theorem gap_prod (x' y' : Deck F B) :
    gap m (x.prod x') (y.prod y') = gap m x y + gap m x' y' := by
  simp only [gap, nsmul_prod, ← add_prod, ent_prod]
  ring

@[simp] theorem gap_block (I : Type) [Fintype I] :
    gap m (x.block I) (y.block I) = Fintype.card I * gap m x y := by
  rw [gap, gap, ← block_nsmul, ← block_add, ent_block, ent_block, ent_block]
  ring

theorem gap_map_inj (inj : Function.Injective f) :
    gap m (x.map f) (y.map f) = gap m x y := by
  rw [gap, gap, ← nsmul_map, ← add_map, ent_map_eq _ inj, ent_map_eq _ inj,
    ent_map_eq _ inj]

theorem gap_change :
    gap m z y ≤ gap m x y + gap 1 z x.flip := by
  have h := ruzsa x.flip z (m • y)
  rw [ent_flip, add_comm x.flip, flip_flip] at h
  rw [gap, gap, gap, one_smul, ent_flip]
  linarith

theorem charge_change {x : Deck F A} (hx : x.Full) {m : ℕ} (hm : 0 < m)
    (r : Request F) :
    charge r x f ≤ charge r y f + r.mass * gap m x y := by
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (gap_mono x y (show 1 ≤ m from hm)) r.mass_nonneg) _)
  rw [charge, charge, Request.mass, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have h := dpi' (some v) (hx.reset 0) (y.startsGE_reset 0)
    (Test.additive_exact (r.depth v) f) (r.ok v hv) (by simp)
  rw [← retime_add, ent_retime, ent_retime] at h
  have g := mul_le_mul_of_nonneg_left (ent_change y x f) (r.ok v hv)
  rw [add_comm y x] at g
  rw [mul_assoc (F.weight v), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Laws.weight_nonneg v)
  rw [gap, one_smul]
  linarith only [h, g]

/-- Splitting the gap over kernel and image, with the witness count
doubled on the right. -/
theorem gap_grade {x y k l : Deck F A} {f : A →+ B}
    (hx : x.Full) (hk : Kernel x f k) (hl : Kernel y f l) :
    gap m k l + gap m (x.map f) (y.map f) ≤
      gap (m + m) x y + 2 * x.defect := by
  have low : (k + m • l).ent + (x.map f + m • y.map f).ent ≤
      ((k + m • l) + (x + m • y)).ent := by
    rw [← nsmul_map, ← add_map]
    apply ent_kernel
    rw [add_map, nsmul_map]
    exact zero_entropy_add hk.zero (zero_entropy_nsmul m hl.zero)
  have dom : k + m • l ≤ x + m • y :=
    add_le_add hk.le (nsmul_le_nsmul_right hl.le m)
  have high : ((x + m • y) + (x + m • y)).ent ≤
      (x + (m + m) • y).ent + x.defect := by
    have p := hx.ent_dpi x ((m + m) • y) (.id A)
    rw [map_id, add_comm ((m + m) • y)] at p
    exact (by
      rw [add_add_add_comm, ← add_smul, add_right_comm]
      exact p)
  have h := low.trans ((ent_mono (add_le_add_left dom _)).trans high)
  unfold gap
  linarith only [h, hk.size, hl.size]

end

end Deck

namespace Grade

variable {A B : Type}

private theorem deck_family {I : Type} [Fintype I] [AddCommGroup B]
    (d : F.Desk) (f : F.Sym d → B) :
    Deck.mk (.ofFamily (fun _ : I ↦ d)) 0 (fun w i ↦ f (w i)) =
      (Deck.mk (.single d) 0 f).block I := by
  rw [Deck.block, Deck.pi_mk]
  let e : I ≃ (Σ _ : I, Unit) :=
    ⟨fun i ↦ ⟨i, ()⟩, Sigma.fst, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Deck.reindex _ _ e (.refl _) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

variable [AddCommGroup A] [AddCommGroup B] [Laws F]
variable (p : Packet F A) (f : A →+ B) {r : Request F} {ε : ℝ}
variable (g : Grade p.desk (f ∘ p.signal) r ε)

def kDeck : Deck F A := g.k.deck.push p.signal

omit [Laws F] in
theorem k_budget : (kDeck p f g).Budget (F.ht g.k.desk) :=
  g.k.budget.push _

theorem k_kernel : Deck.Kernel p.deck f (kDeck p f g) where
  le := by
    intro _ _ j z
    obtain ⟨c, s, h, rfl⟩ := z.exists_mk
    rw [kDeck, Packet.deck, Packet.deck, Deck.push_mk, Deck.map_mk, Deck.map_mk,
      Deck.add_mk, Deck.add_mk, Deck.ent_mk, Deck.ent_mk]
    exact g.k_dom.2 c (fun a b ↦ j (p.signal a) + h b)

  zero := by
    rw [kDeck, Packet.deck, Deck.push_mk, Deck.map_mk, Deck.ent_mk]
    exact g.k_trivial
  size := by
    rw [kDeck, Deck.ent_push_eq _ p.inj, g.k.ent_deck, p.ent_deck, g.k_entropy,
      Packet.deck, Deck.map_mk, Deck.ent_mk, sub_add_cancel]

theorem y_le : g.y.deck ≤ (p.deck.map f).block g.I := by
  rw [Packet.deck, Packet.deck, Deck.map_mk, ← deck_family]
  exact Deck.mk_le g.y_dom _ _

theorem y_ent : g.y.deck.ent = ((p.deck.map f).block g.I).ent := by
  rw [g.y.ent_deck, g.y_entropy, Deck.ent_block, Packet.deck, Deck.map_mk, Deck.ent_mk]

end Grade

namespace Deck

theorem exists_kernel [Good F] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (x : Deck F A) (f : A →+ B) :
    ∃ k, Kernel x f k := by
  obtain ⟨p, le, eq, -⟩ := x.pack
  obtain ⟨g⟩ := Good.grade p.desk (f ∘ p.signal) (.nil F) _ zero_lt_one
  have hk := g.k_kernel p f
  exact ⟨g.kDeck p f, hk.le.trans le, hk.zero,
    eq.ge.trans (hk.size.trans (add_le_add_right (ent_mono (map_mono f le)) _))⟩

end Deck
end OAI.NumberTheory.RankCircuits.Flow
