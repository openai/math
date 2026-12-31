module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Mesh

/-!
# Padded representatives

For a word group B decoded on a subgroup of a number field E, we
choose representatives with a second (shadow) coordinate. A constraint
on the pair will supply spacing for carries. In the fixed field case the
second coordinate and constraint can be ignored.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open NumberField

variable {E : Type} [Field E] [NumberField E] {B : Type} [AddCommGroup B]

/-- Partial decoding of elements of E as words in B. -/
structure Decoder (E B : Type) [Field E] [AddCommGroup B] where
  reads : E → B → Prop
  zero : reads 0 0
  sub {x y a b} : reads x a → reads y b → reads (x-y) (a-b)
  single {x a b} : reads x a → reads x b → a = b

namespace Decoder

variable (D : Decoder E B)

/-- Operation on B lifted to multiplication in E. -/
def lifts (m : B → B) (a : E) : Prop :=
  ∀ ⦃x b⦄, D.reads x b → D.reads (a * x) (m b)

/-- Decodes within G. -/
def cell (G : AddSubgroup B) (x : E) : Prop :=
  ∃ b, b ∈ G ∧ D.reads x b

omit [NumberField E] in
lemma cell_zero (G) : D.cell G 0 := ⟨_, G.zero_mem, D.zero⟩

omit [NumberField E] in
lemma cell_sub {G x y} : D.cell G x → D.cell G y → D.cell G (x-y) := by
  rintro ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
  exact ⟨_,G.sub_mem ha hb,D.sub hx hy⟩

omit [NumberField E] in
lemma cell_mono {G H x} (h : G ≤ H) : D.cell G x → D.cell H x := by
  rintro ⟨a,ha,hx⟩
  exact ⟨_,h ha,hx⟩

/-- Algebraic integers decoding within G. -/
def skin (G : AddSubgroup B) : AddSubgroup (𝓞 E) where
  carrier := {x | D.cell G x}
  zero_mem' := D.cell_zero G
  neg_mem' := by
    intro x hx
    rw [← zero_sub x]
    exact D.cell_sub (D.cell_zero G) hx
  add_mem' := by
    intro x y hx hy
    rw [← sub_neg_eq_add, ← zero_sub y]
    exact D.cell_sub hx (D.cell_sub (D.cell_zero G) hy)

end Decoder

/-- Ambient padding constraint. -/
structure Pad (E B : Type) [Field E] [NumberField E] [AddCommGroup B] where
  D : Decoder E B
  screen : AddSubgroup B
  d : ℕ
  line : 𝓞 E → 𝓞 E → Prop
  sub {x y x' y'} : line x y → line x' y' → line (x-x') (y-y')
  mul {x y} : line x y → ∀ a, line (a*x) (a*y)
  cancel {x y} : line (d*x) (d*y) → line x y

variable {A : Type} [AddCommGroup A]

namespace Pad

variable (p : Pad E B)

/-- Representatives at a prefix. The gap is a lower spacing
scale for residual pairs after prefix zero. -/
structure Print (π : B →+ A) where
  put : A → B
  trim_put (u) : π (put u) = u
  put_zero : put 0 = 0
  bound : ℝ
  gap : ℝ
  pos : 0 < gap
  written (u) :
    ∃ x y : 𝓞 E, p.D.reads x (put u) ∧ p.D.cell p.screen y ∧
      p.line x y ∧ house (x : E) ≤ bound ∧ house (y : E) ≤ bound
  space {x y : 𝓞 E} :
    p.D.cell π.ker x → p.D.cell p.screen y → p.line x y →
    house (x : E) ≤ gap → house (y : E) ≤ gap → x = 0

/-- Conditions on a multiplier for transfer. -/
structure Stamp (m : B → B) (a : E) : Prop where
  lifts : p.D.lifts m a
  sealed : ∀ ⦃b⦄, b ∈ p.screen → m b ∈ p.screen
  clear : ∃ t : 𝓞 E, p.d * a = (t : E)

lemma stamp_one : p.Stamp id 1 where
  lifts _ _ h := by rwa [one_mul]
  sealed _ h := h
  clear := ⟨p.d, by simp⟩

variable {p} {m : B → B} {a : E}

lemma Stamp.shadow (h : p.Stamp m a) {x} :
    p.D.cell p.screen x → p.D.cell p.screen (a * x) := by
  rintro ⟨b,hb,hx⟩
  exact ⟨_,h.sealed hb,h.lifts hx⟩

end Pad

namespace Mesh

variable {D : Decoder E B} {screen : AddSubgroup B} {d : ℕ}
  (m : Mesh (D.skin screen) d)

def pad : Pad E B :=
  ⟨D, screen, d, m.line, m.sub, m.mul, m.cancel⟩

variable {π : B →+ A}
private lemma prep (eq : screen = π.ker)
    (start : ∀ u : A, ∃ (x : 𝓞 E) (b : B), π b = u ∧ D.reads x b ∧ house (x : E) ≤ m.R)
    (u : A) :
    ∃ b, π b = u ∧ (u = 0 → b = 0) ∧
      ∃ x y : 𝓞 E, D.reads x b ∧ D.cell screen y ∧ m.line x y ∧
        house (x : E) ≤ 3 * m.R ∧ house (y : E) ≤ 3 * m.R := by
  have hz : house (((0 : 𝓞 E)) : E) = 0 := by simp [house]
  have hz' := hz.le.trans (show 0 ≤ 3 * m.R by linarith [m.pos])
  by_cases h : u = 0
  · subst u
    exact ⟨_, map_zero _, fun _ => rfl, _, _, D.zero, D.cell_zero _, m.zero, hz',hz'⟩
  obtain ⟨x,b,rfl,hx,hb⟩ := start u
  obtain ⟨z,hz₀,w,hw₀,hz₁,hw₁,hl⟩ := m.perturb x 0
  obtain ⟨a,ha,ha'⟩ := hz₀
  rw [eq] at ha
  change π a = 0 at ha
  refine ⟨b-a, by rw [map_sub, ha, sub_zero], fun h' => (h h').elim,
    _, _, D.sub hx ha', D.cell_sub (D.cell_zero _) hw₀, hl, ?_, ?_⟩
  all_goals apply (house_sub ..).trans
  · linarith only [hb,hz₁]
  · linarith only [hz,hw₁,m.pos]

lemma printed (eq : screen = π.ker)
    (start : ∀ u : A, ∃ (x : 𝓞 E) (b : B), π b = u ∧ D.reads x b ∧ house (x : E) ≤ m.R) :
    ∃ l : m.pad.Print π, l.bound = 3 * m.R ∧ l.gap = m.R/64 := by
  choose put h using m.prep eq start
  refine ⟨{
    put
    trim_put u := (h u).1
    put_zero := (h 0).2.1 rfl
    bound := _
    gap := _
    pos := ?_
    written u := (h u).2.2
    space := ?_
  },rfl,rfl⟩
  · linarith [m.pos]
  · intro x y hx hy hl hx' hy'
    rw [← eq] at hx
    exact (m.short hx hy hl hx' hy').1

end Mesh

namespace Decoder

def plain (D : Decoder E B) : Pad E B where
  D := D
  screen := ⊥
  d := 0
  line _ _ := True
  sub _ _ := trivial
  mul _ _ := trivial
  cancel _ := trivial

lemma stamp_plain (D : Decoder E B) {m : B → B} {a}
    (h : D.lifts m a) : D.plain.Stamp m a where
  lifts := h
  sealed := by
    intro b hb
    have he : b = 0 := hb
    change m b = 0
    subst b
    exact D.single (by simpa using h D.zero) D.zero
  clear := ⟨0,by simp [plain]⟩

end Decoder
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
