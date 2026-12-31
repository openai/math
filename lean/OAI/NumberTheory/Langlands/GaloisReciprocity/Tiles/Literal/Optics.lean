module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools

/-!
# Real tile straightening as a codec
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

variable {M : Mission}

section Tier

/-- Two basic tier tags: read all vector letters after column shift;
or read scalar letter after row shift. -/
abbrev tier (r n : ℕ) : Alphabet := .ofFinite (Tile.Tier r n)
abbrev vec (r n : ℕ) : Alphabet := .ofFinite (Fin r → Digit n)

def low (r n : ℕ) (v : Fin r → ℝ) : Port (vec r n) (tier r n) :=
  (Port.right _ _).trans (turn (Y := (digit n).prod (vec r n)) (Tile.lowTierPerm v))

def high (r n : ℕ) (v : Fin r → ℝ) : Port (digit n) (tier r n) :=
  (Port.left _ _).trans (turn (Y := (digit n).prod (vec r n)) (Tile.highTierPerm v))

private lemma packed (S : Sheet M) (v : Fin M.r → ℝ) :
    Packed (S.low v) (.left ..) (low M.r S.c v) := by
  constructor
  · intro x y e
    exact congrArg (fun u : S.K => fun i => (u.2 i).1) e
  · intro x y e h
    apply (S.word.trans (S.tile.lowClear v)).injective
    have h' := congrArg Prod.fst h
    exact Prod.ext h' e
  · have size : Nat.card S.C = Nat.card (digit S.c) * Nat.card (vec M.r S.c) :=
      card_prod (digit S.c) (vec M.r S.c)
    rw [size, ← Setup.twoK]
    ring

private lemma viaFine (S : Sheet M) (v : Fin M.r → ℝ) :
    ViaFine (S.high v) (high M.r S.f v) := by
  constructor
  · intro c x y
    obtain ⟨shift,h⟩ := S.tile.high_fine v
    change S.tile.high v (S.word (c,x)) = S.tile.high v (S.word (c,y)) ↔
      Tile.highTier v x = Tile.highTier v y
    rw [h,h]
    exact add_left_inj (shift c)
  · rfl

variable {S : Sheet M} {V A : Alphabet}

/-- Low readings pack all fine information and leave bonus untouched. -/
lemma Setup.low_kept (a : Setup S V A) (L : Stage M) (d : ℕ) (b : Band) (live : Bool) :
    (a.low L d b live).Kept := by
  intro i
  let v := way L d .low b live i
  let t := Literal.low M.r S.c v
  have h := packed S v
  refine ⟨_, t.trans (.left ..), ?_, ?_, ?_⟩
  · intro x y e
    exact h.reads (u := x.1) (v := y.1) e
  · intro x y e he
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    exact Prod.ext (h.full e e₁) e₂
  · change Nat.card S.K * Nat.card (S.C.prod V) = _ * Nat.card (S.Core.prod V)
    rw [card_prod S.C V, card_prod S.Core V, ← mul_assoc, h.size, mul_assoc]

end Tier

section Straight

variable {r n b : ℕ} [NeZero b]

def rear (r n b : ℕ) [NeZero b] : Alphabet := .ofFinite (Tile.Rear r n b)

def panel (r n b : ℕ) [NeZero b] : Panel where
  n := n
  digit := .ofFinite (Digit 1 × ZMod b)
  rear := rear r n b

private abbrev axes (r : ℕ) (p : Tile.Axis r → Prop) (n b : ℕ) [NeZero b] : Alphabet :=
  .ofFinite (Fin n → {i // p i} → ZMod b)

/-- Read selected axes, keeping the others fixed. -/
private def proj (p : Tile.Axis r → Prop) : Port (axes r p n b) (rear r n b) := by
  classical
  refine
    { get := Tile.project p
      put := fun x y k i => if h : p i then y k ⟨i,h⟩ else x k i
      get_put := ?_
      put_get := ?_
      put_put := ?_ }
  · intro x y; funext k i; simp [Tile.project,i.property]
  · intro x; funext k i; simp [Tile.project]
  · intro x y z; funext k i; by_cases h : p i <;> simp [h]

private lemma card_axes (p : Tile.Axis r → Prop) :
    Nat.card (axes r p n b) = (b ^ Nat.card {i // p i}) ^ n := by
  change Nat.card (Fin n → {i // p i} → ZMod b) = _
  simp [Nat.card_fun, Nat.card_eq_fintype_card]

private lemma card_cells (I : Type) [Finite I] :
    Nat.card ((panel r n b).cells I) = ((2*b) ^ Nat.card I)^n := by
  change Nat.card (Fin n → I → Digit 1 × ZMod b) = _
  simp [Nat.card_fun, Nat.card_eq_fintype_card]

private lemma straight {s : Side} {j : Tile.Axis r}
    {T : Alphabet} [AddCommGroup T] {t : Port T (tier r n)}
    {E : Tile.Ext r n b ≃ Tile.Panel r n b} {err : ℝ}
    (h : Tile.Straightens E (Panel.needed s j) t.get err)
    (size : Nat.card T = (2 ^ n)^Nat.card {i // Panel.needed s j i}) :
    (panel r n b).Straight s j E t err := by
  obtain ⟨σ,g,triangle,f,predict⟩ := h
  let p := Panel.needed s j
  let U := axes r p n b
  let z (c : tier r n) : Port U (rear r n b) :=
    (proj p).trans (turn (σ c))
  refine ⟨U,z,g, inferInstance, inferInstance,f,triangle,?_,predict⟩
  rw [card_cells,size]
  change _ * Nat.card (axes r p n b) = _
  rw [card_axes,mul_pow,mul_pow,← pow_mul,← pow_mul 2 _ _,mul_comm n]

end Straight

section Reader

variable {S : Sheet M} {V A : Alphabet} (a : Setup S V A) {b : ℕ} [NeZero b]

lemma low_code {v : Fin M.r → ℝ} {j : Axis M}
    {E : Tile.Ext M.r S.c b ≃ Tile.Panel M.r S.c b} {err : ℝ}
    (h : Tile.Straightens E (· ≠ j) (Tile.lowTier v) err) :
    a.D.Code (panel M.r S.c b) .low j E (S.low v) err := by
  refine ⟨_,low M.r S.c v,packed S v,straight h ?_⟩
  change Nat.card (Fin M.r → Digit S.c) = _ ^ Nat.card {i // i ≠ j}
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Axis, Tile.Axis]

lemma high_code {v : Fin M.r → ℝ} {j : Axis M}
    {E : Tile.Ext M.r S.f b ≃ Tile.Panel M.r S.f b} {err : ℝ}
    (h : Tile.Straightens E (· = j) (Tile.highTier v) err) :
    a.D.Code (panel M.r S.f b) .high j E (S.high v) err := by
  refine ⟨_,high M.r S.f v,viaFine S v,straight h ?_⟩
  change Nat.card (Digit S.f) = _ ^ Nat.card {i // i = j}
  simp [Nat.card_eq_fintype_card]

end Reader

lemma rear_size (r n b : ℕ) [NeZero b] :
    Real.log (Nat.card (panel r n b).rear) = n * ((r+1) * Real.log b) := by
  have e : Nat.card (panel r n b).rear = (b^(r+1))^n := by
    change Nat.card (Tile.Rear r n b) = _
    simp [Tile.Rear,Nat.card_eq_fintype_card,Tile.Axis]
  simp [e,Real.log_pow]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
